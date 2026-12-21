/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.WeakProductHomotopy
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! # Scheduling coordinate cubes in the ordinary finite-support subspace -/
noncomputable section
open Set Function Topology ContinuousMap HomotopyGroup
open scoped unitInterval Topology.Homotopy

namespace WeakProduct
variable {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] (b : ∀ i, X i)

/-- **The ordinary finite-support subspace of a product.**
Take all tuples equal to the base tuple except at finitely many coordinates, now with the
subspace topology of the ordinary product, rather than the final topology of finite subproducts.

Source: J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press (1999);
page numbers of the author's undated revised online edition, Ch. 22 §1, p. 176, defines the weak
product as this subspace of the product, topology included
([PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)). -/
@[expose]
public def ordinary : Set (∀ i, X i) := {z | {i | z i ≠ b i}.Finite}

/-- **The base tuple as a point of the ordinary finite-support subspace.** -/
public def base : ordinary X b := ⟨b, by change {i | b i ≠ b i}.Finite; simp⟩
omit [∀ i, TopologicalSpace (X i)] in
public theorem base_val : (base X b).val = b := by rfl

/-- **Evaluation at coordinate `i` on the ordinary finite-support subspace.** -/
public def read (i : ι) : C(ordinary X b, X i) := (ContinuousMap.eval i).comp (subtypeVal _)

public theorem read_apply (i : ι) (z : ordinary X b) : read X b i z = z.val i := by rfl

public theorem read_base (i : ι) : read X b i (base X b) = b i := by rfl

-- At s < 1 only finitely many clocks have changed. At s = 1 clock n runs at speed n+1.
private def weight (n : ℕ) (s : I) : ℝ := max 0 (1 - ((n : ℝ) + 1) * (1 - (s : ℝ)))

private def clock (n : ℕ) (s t : I) : I :=
  projIcc 0 1 zero_le_one ((1 + (n : ℝ) * weight n s) * (t : ℝ))

private lemma clock_cont (n : ℕ) : Continuous (fun p : I × I ↦ clock n p.1 p.2) := by
  unfold clock weight; apply continuous_projIcc.comp; fun_prop

private lemma bottom (n : ℕ) (t : I) : clock n 0 t = t := by
  have h : weight n 0 = 0 := by simp [weight]
  simp [clock, h, projIcc_of_mem zero_le_one t.property]

private lemma left (n : ℕ) (s : I) : clock n s 0 = 0 := by simp [clock]

private lemma right (n : ℕ) (s : I) : clock n s 1 = 1 := by
  apply projIcc_of_right_le zero_le_one; change 1 ≤ (1 + _) * 1
  rw [mul_one]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (le_max_left ..))

private lemma unchanged {s : I} (h : s ≠ 1) : ∃ M : ℕ, ∀ n ≥ M, ∀ t, clock n s t = t := by
  have pos : 0 < 1 - (s : ℝ) := sub_pos.mpr (s.2.2.lt_of_ne (fun e ↦ h (Subtype.ext e)))
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 - (s : ℝ)))
  refine ⟨M, fun n hn t ↦ ?_⟩
  have q := (div_lt_iff₀ pos).mp (hM.trans_le (Nat.cast_le.mpr hn))
  have w : weight n s = 0 := max_eq_left (by nlinarith)
  simp [clock, w, projIcc_of_mem zero_le_one t.property]

private lemma finished {t : I} (h : t ≠ 0) : ∃ M : ℕ, ∀ n ≥ M, clock n 1 t = 1 := by
  have ht : 0 < (t : ℝ) := t.2.1.lt_of_ne (fun e ↦ h (Subtype.ext e.symm))
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (t : ℝ))
  refine ⟨M, fun n hn ↦ ?_⟩; have q := (div_lt_iff₀ ht).mp (hM.trans_le (Nat.cast_le.mpr hn))
  apply projIcc_of_right_le zero_le_one; simp [weight]; nlinarith

variable {N : Type*} [DecidableEq N] (o : N)

private def time (n : ℕ) (s : I) (t : I^N) := Function.update t o (clock n s (t o))

private lemma ct (n : ℕ) : Continuous (fun p : I × (I^N) ↦ time o n p.1 p.2) := by
  let g : C(I × (I^N), I × I) := ⟨fun p ↦ (p.1, p.2 o), by fun_prop⟩
  let c : C(I × I, I) := ⟨_, clock_cont n⟩
  exact (continuous_snd : Continuous (Prod.snd : I × (I^N) → I^N)).update o (c.comp g).continuous

private def slice (n : ℕ) (s : I) : C(I^N, I^N) :=
  (⟨_, ct o n⟩ : C(I × (I^N), I^N)).comp ((ContinuousMap.const _ s).prodMk (.id _))

private lemma bt (n : ℕ) (s : I) {t : I^N}
    (h : t ∈ Cube.boundary N) : time o n s t ∈ Cube.boundary N := by
  obtain ⟨j, hj⟩ := h; refine ⟨j, ?_⟩; by_cases he : j = o
  · subst j; simp only [time, update_self]; rcases hj with a | a
    · exact Or.inl (a ▸ left n s)
    · exact Or.inr (a ▸ right n s)
  · simpa only [time, update_of_ne he] using hj

private lemma start_time (n : ℕ) (t : I^N) : time o n 0 t = t := by simp [time, bottom]

variable (e : ι ↪ ℕ)

private lemma finite_early (M : ℕ) : {i | e i < M}.Finite :=
  (finite_lt_nat M).preimage e.injective.injOn

private lemma end_support (p : ∀ i, GenLoop N (X i) (b i)) (t : I^N) :
    {i | p i (time o (e i) 1 t) ≠ b i}.Finite := by
  by_cases h : t o = 0
  · apply finite_empty.subset; intro i hi
    exact (hi ((p i).2 _ ⟨o, Or.inl (by simp [time, h, left])⟩)).elim
  · obtain ⟨M, hM⟩ := finished h; apply (finite_early e M).subset
    intro i hi; by_contra ge
    exact hi ((p i).2 _ ⟨o, Or.inr (by simp [time, hM _ (le_of_not_gt ge)])⟩)

private def packed (p : ∀ i, GenLoop N (X i) (b i)) : GenLoop N (ordinary X b) (base X b) :=
  ⟨⟨fun t ↦ ⟨fun i ↦ p i (time o (e i) 1 t), end_support X b o e p t⟩,
    (continuous_pi fun i ↦ (p i).1.continuous.comp (slice o (e i) 1).continuous).subtype_mk _⟩,
    fun t ht ↦ Subtype.ext (funext fun i ↦ (p i).2 (time o (e i) 1 t) (bt o (e i) 1 ht))⟩

private def pieces (p : GenLoop N (ordinary X b) (base X b)) (i : ι) :=
  GenLoop.mapOfEq (read X b i) (read_base X b i) p

private lemma squeeze (p : GenLoop N (ordinary X b) (base X b)) :
    GenLoop.Homotopic p (packed X b o e (pieces X b p)) := by
  let z (v : I × (I^N)) (i : ι) := (p (time o (e i) v.1 v.2)).val i
  have fin (v : I × (I^N)) : {i | z v i ≠ b i}.Finite := by
    by_cases h : v.1 = 1
    · change {i | (p (time o (e i) v.1 v.2)).val i ≠ b i}.Finite; rw [h]
      exact end_support X b o e (pieces X b p) v.2
    · obtain ⟨M, hM⟩ := unchanged h
      apply ((finite_early e M).union (p v.2).property).subset; intro i hi
      by_cases small : e i < M; · exact Or.inl small
      apply Or.inr; change (p v.2).val i ≠ b i; change (p (time o (e i) v.1 v.2)).val i ≠ b i at hi
      simpa only [time, hM _ (le_of_not_gt small), update_eq_self] using hi
  refine ⟨{
    toFun := fun v ↦ ⟨z v, fin v⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := fun _ ↦ rfl
    prop' := ?_ }⟩
  · exact (continuous_pi (fun i ↦ ((read X b i).continuous.comp p.1.continuous).comp (ct o
      (e i)))).subtype_mk _
  · intro t; apply Subtype.ext; funext i; simp [z, start_time]
  · intro s t ht; rw [p.2 t ht]; apply Subtype.ext; funext i
    change (p (time o (e i) s t)).val i = (base X b).val i
    exact congrArg (fun y : ordinary X b ↦ y.val i) (p.2 _ (bt o (e i) s ht))

private lemma coord_squeeze (n : ℕ) {Z : Type*} [TopologicalSpace Z] {z : Z} (p : GenLoop N Z z) :
    GenLoop.Homotopic p ⟨⟨fun v ↦ p (time o n 1 v), p.1.continuous.comp (slice o n 1).continuous⟩,
      fun v h ↦ p.2 (time o n 1 v) (bt o n 1 h)⟩ := by
  refine ⟨{toFun := fun v ↦ p (time o n v.1 v.2), continuous_toFun := p.1.continuous.comp (ct o n),
           map_zero_left := ?_, map_one_left := fun _ ↦ rfl, prop' := ?_}⟩
  · intro v; rw [start_time]; rfl
  · intro s v hv; exact (p.2 _ (bt o n s hv)).trans (p.2 _ hv).symm

private lemma packed_congr (p q : ∀ i, GenLoop N (X i) (b i)) (H : ∀ i, GenLoop.Homotopic (p i)
    (q i)) :
    GenLoop.Homotopic (packed X b o e p) (packed X b o e q) := by
  let h (i : ι) := (H i).some
  let loops (s : I) (i : ι) : GenLoop N (X i) (b i) := ⟨(h i).toHomotopy.curry s,
    fun v hv ↦ ((h i).eq_fst s hv).trans ((p i).2 v hv)⟩
  refine ⟨{ toFun := fun v ↦ (packed X b o e (loops v.1)) v.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · apply Continuous.subtype_mk; apply continuous_pi; intro i
    exact (h i).continuous.comp (continuous_fst.prodMk ((slice o
      (e i) 1).continuous.comp continuous_snd))
  · intro v; exact Subtype.ext (funext fun i ↦ (h i).apply_zero _)
  · intro v; exact Subtype.ext (funext fun i ↦ (h i).apply_one _)
  · intro s v hv; exact ((packed X b o e (loops s)).2 _ hv).trans ((packed X b o e p).2 _ hv).symm

/-- **Positive homotopy groups in the ordinary countable finite-support subspace.**
With the ordinary product-subspace topology on finite-support tuples of a countable family,
coordinate projection identifies every positive homotopy group with the full product of the
coordinate groups. No finite-support condition remains on the tuple of homotopy classes.

Source: Derived here as a comparison with J. P. May, *A Concise Course in Algebraic Topology*,
University of Chicago Press (1999); page numbers of the author's undated revised online edition,
Ch. 22 §1, pp. 176–177; these are the ordinary subspace topology and its coordinate projections
([PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)). -/
public theorem ordinary_coordinates [Countable ι] (k : ℕ) :
    ∃ E : π_ (k + 1) (ordinary X b) (base X b) ≃* (∀ i, π_ (k + 1) (X i) (b i)),
      ∀ a i, E a i = mapOfEq (read X b i) (read_base X b i) a := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let e : ι ↪ ℕ := ⟨f, hf⟩
  let coord :=
    MonoidHom.pi (fun i ↦ mapOfEqMonoidHom (N := Fin (k + 1)) (read X b i) (read_base X b i))
  refine ⟨MulEquiv.ofBijective coord ⟨?_, ?_⟩, fun _ _ ↦ rfl⟩
  · rintro ⟨p⟩ ⟨q⟩ eq; apply Quotient.sound
    have H (i : ι) : GenLoop.Homotopic (pieces X b p i) (pieces X b q i) :=
      Quotient.exact (congrFun eq i)
    exact ((squeeze X b 0 e p).trans (packed_congr X b 0 e _ _ H)).trans (squeeze X b 0 e q).symm
  · intro v
    choose p hp using fun i ↦ Quotient.exists_rep (v i)
    refine ⟨⟦packed X b 0 e p⟧, funext fun i ↦ ?_⟩
    exact (Quotient.sound (coord_squeeze 0 (e i) (p i)).symm).trans (hp i)

end WeakProduct
end
