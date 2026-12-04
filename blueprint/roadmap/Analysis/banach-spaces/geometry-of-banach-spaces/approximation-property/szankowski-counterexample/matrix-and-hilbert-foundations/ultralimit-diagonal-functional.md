---
declaration: def
---

# Ultralimit functionals on the diagonal lift

Fix one ultrafilter $\mathcal U$ containing all cofinite subsets of the positive integers. For a uniformly bounded family $\psi_m\in B(H_0)^*$, define $L_{\mathcal U}\psi(S)=\lim_{m\to\mathcal U}\psi_m(R_m(S))$. This is a bounded complex-linear functional in the full norm dual of $B(\mathcal H)$, with $\|L_{\mathcal U}\psi\|\le\limsup_m\|\psi_m\|$.

## Construction

The scalar values lie in a compact complex disk. Apply the compact-ultrafilter criterion to their image ultrafilter; disjoint small disks prove uniqueness of the limit. Direct addition and scalar estimates show that limits preserve finite linear combinations. A cofinite ultrafilter discards finite exceptions, so any eventual norm bound $C$ gives $|L_{\mathcal U}\psi(S)|\le C\|S\|$. Apply this with bounds approaching the limsup.

## Depends on

- [Diagonal operator lifts and compressions](diagonal-operator-lift.md)
- [A cofinite ultrafilter on an infinite set](../../../../../../Topology/compactness/ultrafilters/free-cofinite-ultrafilter.md)

## Proof depends on

- [The ultrafilter criterion for compactness](../../../../../../Topology/compactness/ultrafilters/compact-ultrafilter-criterion.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../../Topology/metric-spaces/heine-borel.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Lim functional and(2.0)*, printed p94.
