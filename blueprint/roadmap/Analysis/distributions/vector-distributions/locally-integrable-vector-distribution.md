# Locally integrable Banach-valued functions define distributions

Let F be a real Banach space, Omega⊆R^d open and f locally Bochner integrable on Omega. For finite or infinite test order m, T_f(phi)=integral phi(x)f(x)dx defines an F-valued distribution. The pairing is bilinear without complex conjugation.

## Proof sketch

On a compact support stage, ||T_f(phi)||≤||phi||_infinity integral_C||f||. This gives continuity on each stage and hence on the locally convex inductive test space. The integral construction and its locally integrable action theorem give this map.

## Depends on

- [Vector-valued distributions with compact convergence](vector-distribution.md)
- [Test functions of fixed regularity](../test-function-spaces/smooth-test-function-space.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/Distribution.lean), Distribution.ofFun, ofFun_apply and the explicit nonintegrable-zero convention, lines291–319.
