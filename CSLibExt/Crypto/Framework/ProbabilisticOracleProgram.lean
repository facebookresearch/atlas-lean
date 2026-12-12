/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.LazySampling
public import CSLibExt.Crypto.Framework.Monadic

/-!
# Probabilistic oracle programs

The existing free monad over `WithSample Smp P` supplies the syntax and sequencing. We interpret
it against a probabilistic handler whose next state can depend on the current state, query and
answer. The private sampling operations leave that state unchanged. `uniformFinFamily` supplies
uniform private draws of every positive size, and `uniformThen` constructs a draw and continuation.
`FiniteTree` identifies the finite-tree fragment: only response types at actual operation nodes
need to be finite, not every response type of the interface. The interpreter also handles
well-founded trees with infinite branching.

## References

* M. Bellare and P. Rogaway, *The Security of Triple Encryption and a Framework for Code-Based
  Game-Playing Proofs*, EUROCRYPT 2006, LNCS 4004, Sections 3.1–3.2 (sample-then-assign and game
  oracles).
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 2.3.3 (interactive state) and Section 4.4.1, Attack Game 4.2 (adaptive oracle calls).
-/

@[expose] public section

namespace Cslib.Crypto.Framework

universe u v w

open Cslib.Probability.PMF

/-- **Private uniform draws.** Operation `n` samples uniformly from `Fin (n + 1)`. The index is one
less than the size: size one is deterministic and there is no operation of size zero. This is
finite uniform sample-then-assign (Bellare and Rogaway, Sections 3.1–3.2), using a numbered set. -/
noncomputable abbrev uniformFinFamily : SampleFam.{u} :=
  ⟨ULift.{u} ℕ, fun n => ULift.{u} (Fin (n.down + 1)),
    fun n => uniformOfFintype (ULift.{u} (Fin (n.down + 1)))⟩

variable {Smp : SampleFam.{u}} {P : PFunctor.{u, u}} {σ : Type v} {X : Type w}

/-- **Numbered private draw.** Construct a sampling node for a uniform draw from `Fin (n + 1)`
and pass its result to `k`. The lift to the interface universe is internal to the operation. -/
noncomputable def uniformThen (n : ℕ) (k : Fin (n + 1) → (WithSample uniformFinFamily P).FreeM X) :
    (WithSample uniformFinFamily P).FreeM X :=
  sampleThen (Smp := uniformFinFamily) ⟨n⟩ fun b => k b.down

/-- **Finite probabilistic oracle tree.** A return is finite; an operation node is finite if
its response type is finite and each response has a finite continuation. Only the response
types at nodes of the program are constrained, including on branches a particular handler
never takes. With `uniformFinFamily` all sampling nodes have finite response types. -/
inductive FiniteTree : (WithSample Smp P).FreeM X → Prop
  | pure (x : X) : FiniteTree (pure x)
  | node (a : (WithSample Smp P).A) (k : (WithSample Smp P).B a → (WithSample Smp P).FreeM X)
      (hfinite : Finite ((WithSample Smp P).B a)) (hk : ∀ r, FiniteTree (k r)) :
      FiniteTree (.liftBind a k)

/-- **Finite query node.** Finiteness only requires the response type of the query being made
and the finiteness of its continuations. -/
theorem FiniteTree.queryThen (q : P.A) [Finite (P.B q)]
    {k : P.B q → (WithSample Smp P).FreeM X} (hk : ∀ r, FiniteTree (k r)) :
    FiniteTree (Framework.queryThen q k) :=
  .node (.inr q) k ‹Finite (P.B q)› hk

/-- **Finite query nodes have finite response types.** This concerns the particular query `q`,
independently of the handler and the support of its response distribution. -/
theorem FiniteTree.finite_response_of_queryThen (q : P.A)
    {k : P.B q → (WithSample Smp P).FreeM X} (hc : FiniteTree (Framework.queryThen q k)) :
    Finite (P.B q) := by
  unfold Framework.queryThen at hc
  cases hc with
  | node _ _ hf _ => exact hf

/-- **Finite numbered draw.** A private uniform draw has finitely many branches, so its tree
is finite if each of the numbered continuations is finite. -/
theorem FiniteTree.uniformThen (n : ℕ)
    {k : Fin (n + 1) → (WithSample uniformFinFamily P).FreeM X}
    (hk : ∀ r, FiniteTree (k r)) : FiniteTree (Framework.uniformThen n k) := by
  change FiniteTree (.liftBind (Sum.inl (ULift.up n))
    (fun r : ULift.{u} (Fin (n + 1)) => k r.down))
  exact .node _ _ (inferInstanceAs (Finite (ULift.{u} (Fin (n + 1))))) (fun r => hk r.down)

/-- **Sequencing finite trees.** Replacing the return leaves of a finite tree by finite
continuation trees preserves finiteness. -/
theorem FiniteTree.bind {Y : Type*} {c : (WithSample Smp P).FreeM X}
    (hc : FiniteTree c) {k : X → (WithSample Smp P).FreeM Y} (hk : ∀ x, FiniteTree (k x)) :
    FiniteTree (c.bind k) := by
  induction hc with
  | pure x => exact hk x
  | node a f hf _ ih => exact .node a (fun r => (f r).bind k) hf ih

/-- **Running a probabilistic oracle program.** Given a dependent oracle interface `P`, a private
sampling family `Smp` and a handler `h` returning a distribution of the answer and next state,
interpret a `WithSample Smp P` program from state `s`. A return yields the output and `s`; a
query calls `h` and continues with the sampled answer at the sampled next state; a private draw
samples `Smp.dist i` and continues at `s`. With `uniformFinFamily` the private draws are uniform on
nonempty finite sets (Bellare and Rogaway, Sections 3.1–3.2). `P` and `Smp` share a universe, as
required by `WithSample`; the state and output types can be in separate universes. The result
is a probability mass function on output and final state. -/
noncomputable def runProbabilisticOracle (h : (s : σ) → (q : P.A) → PMF (P.B q × σ)) :
    (WithSample Smp P).FreeM X → σ → PMF (X × σ)
  | .pure x, s => PMF.pure (x, s)
  | .liftBind (.inl i) k, s => (Smp.dist i).bind fun x => runProbabilisticOracle h (k x) s
  | .liftBind (.inr q) k, s => (h s q).bind fun p => runProbabilisticOracle h (k p.1) p.2

variable (h : (s : σ) → (q : P.A) → PMF (P.B q × σ))

/-- **Return.** Returning a value leaves the handler's state unchanged. -/
@[simp] theorem runProbabilisticOracle_pure (x : X) (s : σ) :
    runProbabilisticOracle (Smp := Smp) h (pure x) s = PMF.pure (x, s) := rfl

/-- **Private draw.** Sampling uses the specified distribution and does not call the handler or
change its state before running the continuation. -/
@[simp] theorem runProbabilisticOracle_sampleThen (i : Smp.ι)
    (k : Smp.B i → (WithSample Smp P).FreeM X) (s : σ) :
    runProbabilisticOracle h (sampleThen i k) s =
      (Smp.dist i).bind fun x => runProbabilisticOracle h (k x) s := rfl

/-- **Uniform draw.** A numbered private draw uses the uniform mass function on `Fin (n + 1)`
and leaves the handler state unchanged before `k` runs. -/
theorem runProbabilisticOracle_uniform (n : ℕ)
    (k : Fin (n + 1) → (WithSample uniformFinFamily P).FreeM X) (s : σ) :
    runProbabilisticOracle h (uniformThen n k) s =
      (uniformOfFintype (Fin (n + 1))).bind fun x => runProbabilisticOracle h (k x) s := by
  rw [uniformThen, runProbabilisticOracle_sampleThen,
    ← uniformOfFintype_map_equiv (Equiv.ulift : ULift.{u} (Fin (n + 1)) ≃ Fin (n + 1)),
    PMF.bind_map]
  rfl

/-- **Oracle query.** The continuation uses the handler's sampled answer and updated state. -/
@[simp] theorem runProbabilisticOracle_queryThen (q : P.A)
    (k : P.B q → (WithSample Smp P).FreeM X) (s : σ) :
    runProbabilisticOracle h (queryThen q k) s =
      (h s q).bind fun p => runProbabilisticOracle h (k p.1) p.2 := rfl

/-- **Sequencing.** The second program starts from the first program's final state, and its code
is selected by the first program's output. -/
theorem runProbabilisticOracle_bind {Y : Type*} (k : X → (WithSample Smp P).FreeM Y) :
    ∀ (c : (WithSample Smp P).FreeM X) (s : σ),
      runProbabilisticOracle h (c.bind k) s =
        (runProbabilisticOracle h c s).bind fun p => runProbabilisticOracle h (k p.1) p.2
  | .pure _, _ => by simp [PFunctor.FreeM.bind, runProbabilisticOracle, PMF.pure_bind]
  | .liftBind (.inl i) f, s => by
    change runProbabilisticOracle h (sampleThen i fun x => (f x).bind k) s =
      (runProbabilisticOracle h (sampleThen i f) s).bind _
    simp only [runProbabilisticOracle_sampleThen, PMF.bind_bind]
    exact congrArg (PMF.bind (Smp.dist i)) (funext fun x => runProbabilisticOracle_bind k (f x) s)
  | .liftBind (.inr q) f, s => by
    change runProbabilisticOracle h (queryThen q fun x => (f x).bind k) s =
      (runProbabilisticOracle h (queryThen q f) s).bind _
    simp only [runProbabilisticOracle_queryThen, PMF.bind_bind]
    exact congrArg (PMF.bind (h s q)) (funext fun p =>
      runProbabilisticOracle_bind k (f p.1) p.2)

-- Mapping the output of a program maps the output of its run.
theorem runProbabilisticOracle_map {Y : Type*} (f : X → Y) (c : (WithSample Smp P).FreeM X)
    (s : σ) : runProbabilisticOracle h (c.map f) s =
      (runProbabilisticOracle h c s).map (Prod.map f id) := by
  rw [← PFunctor.FreeM.bind_pure_comp, runProbabilisticOracle_bind, ← PMF.bind_pure_comp]
  rfl

/-- **Stateless interpretation.** For an oracle that ignores and preserves the state, the joint
law is the existing stateless evaluation paired with the initial state. In particular this models
an ordinary stateless oracle using a singleton state space. -/
theorem runProbabilisticOracle_stateless (O : (q : P.A) → PMF (P.B q)) :
    ∀ (c : (WithSample Smp P).FreeM X) (s : σ),
      runProbabilisticOracle (fun s q => (O q).map fun x => (x, s)) c s =
        (FreeM.evalPMF (withSampleOracle Smp O) c).map (fun x => (x, s))
  | .pure _, _ => by simp [PFunctor.FreeM.pure_eq_pure, PMF.pure_map]
  | .liftBind (.inl i) k, s => by
    change runProbabilisticOracle _ (sampleThen i k) s =
      (FreeM.evalPMF (withSampleOracle Smp O) (sampleThen i k)).map _
    simp only [runProbabilisticOracle_sampleThen, evalPMF_sampleThen, PMF.map_bind]
    exact congrArg (PMF.bind (Smp.dist i)) (funext fun x =>
      runProbabilisticOracle_stateless O (k x) s)
  | .liftBind (.inr q) k, s => by
    change runProbabilisticOracle _ (queryThen q k) s =
      (FreeM.evalPMF (withSampleOracle Smp O) (queryThen q k)).map _
    simp only [runProbabilisticOracle_queryThen, evalPMF_queryThen, PMF.map_bind, PMF.bind_map]
    exact congrArg (PMF.bind (O q)) (funext fun x => runProbabilisticOracle_stateless O (k x) s)

/-- **Query-only specialization.** An embedded homogeneous oracle computation has exactly the
joint output and final-state law of `LazySampling.runState`, for any randomized stateful handler. -/
theorem runProbabilisticOracle_embed {Q R : Type u} (O : σ → Q → PMF (R × σ)) :
    ∀ (c : OracleComp Q R X) (s : σ),
      runProbabilisticOracle (Smp := Smp) O (embed c) s = LazySampling.runState O c s
  | .pure _, _ => rfl
  | .liftBind q k, s => by
    change runProbabilisticOracle O (queryThen q (fun x => embed (Smp := Smp) (k x))) s = _
    rw [runProbabilisticOracle_queryThen, LazySampling.runState]
    exact congrArg (PMF.bind (O s q)) (funext fun p => runProbabilisticOracle_embed O (k p.1) p.2)

end Cslib.Crypto.Framework
