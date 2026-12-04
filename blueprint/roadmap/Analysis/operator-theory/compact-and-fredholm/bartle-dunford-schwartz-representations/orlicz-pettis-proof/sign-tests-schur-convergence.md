# Uniformly bounded ℓ1 sequences tested on all subsets converge in norm

Let \(a_n\in\ell^1(\mathbb N;\mathbb R)\) have uniformly bounded ℓ1 norms. If \(\sum_{i\in J}a_n(i)\to0\) for every \(J\subseteq\mathbb N\), then \(\lVert a_n\rVert_1\to0\).

## Proof outline

The same convergence holds against every finite-valued bounded sequence, since it is a finite linear combination of subset indicators. Approximate any bounded real sequence uniformly by finite-valued ones. The uniform ℓ1 norm bound controls the error. Every ℓ1 dual functional is a bounded-sequence pairing, so the sequence is weakly null; apply the existing Schur theorem.

## Depends on

- [The $\ell^1$ norm is the sum of the coordinate norms](../../../../banach-spaces/sequence-spaces/schur-s-theorem-on-weak-convergence-in/l1-norm-eq-tsum.md)

## Proof depends on

- [Every functional on $\ell^p$ comes from an $\ell^q$ sequence](../../../../banach-spaces/sequence-spaces/duals-of-p-and-c/lp-dual-pairing-surjective.md)
- [Schur's theorem](../../../../banach-spaces/sequence-spaces/schur-s-theorem-on-weak-convergence-in/schur-tendsto-of-weak-tendsto.md)
- [The $\ell^1$ norm is the sum of the coordinate norms](../../../../banach-spaces/sequence-spaces/schur-s-theorem-on-weak-convergence-in/l1-norm-eq-tsum.md)

## Sources

- C. W. McArthur, On a theorem of Orlicz and Pettis, Pacific Journal of Mathematics 22(2) (1967), 297–302. [Source edition](https://msp.org/pjm/1967/22-2/pjm-v22-n2-p12-p.pdf). Proof of Theorem1, p299, with the uniform-bound step explicit.
