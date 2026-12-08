# Finite-chaos truncated generator and alternating continued-fraction resolvent bounds

Truncating the Fock-space generator $\mathcal{L} = \mathcal{L}_0 + \mathcal{A}_+ + \mathcal{A}_-$ to chaos degrees $2 \le n \le M$ produces an exact continued-fraction Schur-complement recursion on $\mathcal{H}_2$ whose odd and even truncations yield alternating lower and upper bounds on the full resolvent.

For integer $M \ge 2$, let $P_{[2, M]}$ be the orthogonal projection onto $\bigoplus_{n=2}^M \mathcal{H}_n$, let $\mathcal{L}_{[2, M]} := P_{[2, M]} \mathcal{L} P_{[2, M]}$ be the block-tridiagonal truncated generator on $\bigoplus_{n=2}^M \mathcal{H}_n$, and note that on the full space $\bigoplus_{n \ge 1} \mathcal{H}_n$ the contribution of $\mathcal{H}_1$ to the $\mathcal{H}_2$-projected resolvent is the nonnegative operator $-\mathcal{A}_+ (\mu - \mathcal{L}_0)^{-1} \mathcal{A}_- = \mathcal{A}_+ (\mu - \mathcal{L}_0)^{-1} \mathcal{A}_+^* \ge 0$.

**Lemma (Alternating continued-fraction bounds for the $\mathcal{H}_2$ resolvent).** Define the nonnegative self-adjoint Schur-complement operators $\mathcal{S}^{(M)}_n$ on $\mathcal{H}_n$ ($2 \le n \le M$) inductively from the top chaos $n = M$ downward by $\mathcal{S}^{(M)}_M := 0$ and

$$
\mathcal{S}^{(M)}_n := -\mathcal{A}_- \bigl(\mu - \mathcal{L}_0 + \mathcal{S}^{(M)}_{n+1}\bigr)^{-1} \mathcal{A}_+ = \mathcal{A}_+^* \bigl(\mu - \mathcal{L}_0 + \mathcal{S}^{(M)}_{n+1}\bigr)^{-1} \mathcal{A}_+, \qquad 2 \le n \le M - 1.
$$

Then for every $\mu > 0$ and every $f \in \mathcal{H}_2$:

1. *(Exact finite-chaos Schur complement on $\bigoplus_{n=2}^M \mathcal{H}_n$.)*

$$
P_2 \bigl(\mu - \mathcal{L}_{[2, M]}\bigr)^{-1} P_2 = \bigl(\mu - \mathcal{L}_0 + \mathcal{S}^{(M)}_2\bigr)^{-1},
$$

and adding the $\mathcal{H}_1$ coupling simply adds the nonnegative operator $-\mathcal{A}_+(\mu - \mathcal{L}_0)^{-1}\mathcal{A}_- = \mathcal{A}_+(\mu - \mathcal{L}_0)^{-1}\mathcal{A}_+^* \ge 0$ inside the inverse (which only decreases the resolvent).
2. *(Monotone alternating bracketing.)* Because $\mathcal{S}^{(M)}_{n+1} \mapsto \mathcal{A}_+^*(\mu - \mathcal{L}_0 + \mathcal{S}^{(M)}_{n+1})^{-1}\mathcal{A}_+$ is operator-antitone on positive operators, the sequence $\mathcal{S}^{(M)}_2$ alternates monotonically with parity: for every $k \ge 1$,

$$
\bigl(\mu - \mathcal{L}_0 + \mathcal{S}^{(2k+1)}_2\bigr)^{-1} \le P_2 (\mu - \mathcal{L}_{[2, \infty)})^{-1} P_2 \le \bigl(\mu - \mathcal{L}_0 + \mathcal{S}^{(2k)}_2\bigr)^{-1}.
$$

## Depends on

- [Yau's variational formula for resolvents of generators with antisymmetric drift](variational-formula-for-antisymmetric-generator-resolvents.md)
- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Proof depends on

- [Yau's variational formula for resolvents of generators with antisymmetric drift](variational-formula-for-antisymmetric-generator-resolvents.md)
- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Section 3.2, Proposition 3.7, [Wiley](https://doi.org/10.1002/cpa.22108).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), pp. 85–118, Section 3.3, [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
