# Tor1 detects the kernel after tensoring a flat presentation

If 0→I→P→B→0 is exact as R-modules and P is flat over R, then for any R-module N the natural sequence 0→Tor_1^R(B,N)→I⊗_R N→P⊗_R N→B⊗_R N→0 is exact. In particular Tor1(B,N)=0 makes the kernel of P_N→B_N equal to I_N.

## Proof sketch

Tensor a free resolution of N with the short exact presentation. Flatness of P kills its positive Tor groups, and the long exact homology sequence gives the displayed exact window. The balanced Tor comparison exchanges its two arguments. The connecting map and the inclusion are those induced by the specified short exact sequence, so the result is natural in N.

## Depends on

- [Tor modules of ordinary modules](../../../Algebra/not-yet-classified/serre-positivity-conjecture/tor-module.md)
- [Tensoring with a flat module preserves exactness](../../modules/tensor-with-a-flat-module-preserves-exactness.md)

## Sources

- The Stacks Project, fixed revision a04446e (28 July 2026), Commutative Algebra — [source edition](https://github.com/stacks/stacks-project/blob/a04446e/algebra.tex), section-tor, lemma-long-exact-sequence-tor and lemma-no-spectral-sequence, balanced Tor proof.
- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics 316 (2017), 576–612, DOI 10.1016/j.aim.2016.08.040 — [source edition](https://arxiv.org/pdf/1507.01925v1), Proof of Lemma 5.11, kernel I after residue-field base change.
