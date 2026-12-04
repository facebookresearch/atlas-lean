# Reproduce the equal-share equilibrium

Use a checkout containing the [equal-share module](https://github.com/facebookresearch/atlas-lean/blob/918ca44c211627e448ff59bc049f77bd4c6b835a/Domains/Economics/Exchange/EqualShare.lean). Build `lake build Domains.Economics.Exchange.EqualShare` from the repository root, save the following as `Capstone.lean`, then run `lake env lean Capstone.lean`. The client imports only the production module: neither a notebook nor any exercise fixture supplies an equilibrium hypothesis for the two price witnesses. The last line prints the transitive axioms for the theorem classifying every clearing price and allocation.

```lean
import Domains.Economics.Exchange.EqualShare

/- Import only the production module. Reconstruct the demands, recover the real allocation,
   test the normalized quote, and exclude an unequal quote for every candidate allocation. -/
open MathlibExt.Economics.Exchange.EqualShare Matrix

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : Fin 2 → Fin 2 → ℝ) :
    (∀ i, Economics.Consumer.IsMarshallianDemand (economy.utility i) {z | 0 ≤ z}
      ![a, b] (![a, b] ⬝ᵥ economy.endowment i) (x i)) ↔
      x = ![![1, a / b], ![b / a, 1]] := demands_iff ha hb x

example : economy.IsWalrasianEquilibrium ![1, 1] (fun _ => ![1, 1]) := unit_equilibrium

example (p : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) (h : economy.IsWalrasianEquilibrium p x) :
    (∃ t : ℝ, 0 < t ∧ p = t • ![1, 1]) ∧ x = fun _ => ![1, 1] :=
  (equilibrium_ray_iff p x).mp h

example : economy.IsWalrasianEquilibrium ![1/2, 1/2] (fun _ => ![1, 1]) :=
  (equilibrium_iff (by norm_num) (by norm_num) _).2 ⟨rfl, rfl⟩

example (x : Fin 2 → Fin 2 → ℝ) : ¬ economy.IsWalrasianEquilibrium ![2, 1] x := by
  intro h
  have := ((equilibrium_iff (by norm_num) (by norm_num) _).1 h).1
  norm_num at this

#print axioms equilibrium_ray_iff
```

The third example is the uniqueness direction. Its `h` is an **arbitrary** equilibrium, not a claim that any particular quote clears. The two separate price witnesses prove existence. At `(2,1)` the derived demands total `(3/2,3)` rather than `(2,2)`; every possible allocation is ruled out at those prices.

[Course home](README.md) · [Proof index](proofs.md)
