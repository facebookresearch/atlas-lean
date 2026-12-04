# Finite matrices representing the grouped sums

Put \(r=\max(m,n+1)\). Let \(E\subset D_r\) select prefix \(\alpha\), \(i_n^0=e,i_n^1\in S\); let \(G_h\subset D_r\) select prefix \(\beta\), \(j_n^1=f,j_n^0\in A,j_{n+1}=h\). Set \(\Omega_h=P_EU_{m,r}P_{G_h}\). The grouped stage vector is \((\sum_{h\ne g}\Omega_h)\otimes Y_{>r}\). For \(m>n\), its grouped functional is \(|D_m|^{-1}\Lambda_{\Omega_g,\tau_m}\). Row-refinement formulas use the transposed finite matrices.

## Construction

Sum the selected prefix corners and use \(x^m=U_{m,r}\otimes Y_{>r}\). At \(m>n\), the finite trace moves the two scalar projections onto its density, giving \(\Omega_g\). Symmetry of the finite kernels gives the row formulas. No late-stage functional formula is asserted for the finitely many \(m\le n\).

## Depends on

- [Boundary groups for the tensor increment](boundary-group-data.md)
- [The stage operator and functional pairs](../tensor-certificate-construction/stage-operator-functional-pairs.md)

## Proof depends on

- [Controlled-Hadamard factorization proves unitarity](../tensor-certificate-construction/controlled-hadamard-unitarity.md)
- [Finite trace matrices paired with a tail functional](../matrix-and-hilbert-foundations/finite-trace-tail-functional.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Omega_h,Omega-prime_h and identification before Lemma3 proof, printed pp100–101.
