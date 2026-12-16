# Soundness of algebraic certificate verification for telescoping, integration, and Ore ideals

Finite algebraic witnesses certify creative-telescoping identities, elementary antiderivatives, and Ore-ideal memberships purely by exact algebraic verification, independently of how those witnesses were constructed.

Let $K$ be a field of characteristic $0$. The following three finite-witness verification principles hold unconditionally from the stated algebraic checks:

1. **Creative-telescoping and recurrence certification:** Let $F, G : \mathbb{N} \times \mathbb{Z} \to K$ be functions such that for every $n \in \mathbb{N}$, $F(n, \cdot)$ has finite support in $\mathbb{Z}$ and $G(n, k) = 0$ for all sufficiently large $|k|$. Let $L(n, S_n) = \sum_{j=0}^{J} a_j(n) S_n^j$ ($a_j \in K[n]$, $a_J \neq 0$), let $N_0 \in \mathbb{N}$ exceed all nonnegative integer roots of $a_J$, and let $(B_n)_{n \ge 0}$ be a sequence in $K$. If (i) $\sum_{j=0}^{J} a_j(n) F(n + j, k) = G(n, k + 1) - G(n, k)$ holds for all $n \in \mathbb{N}$ and $k \in \mathbb{Z}$, (ii) $\sum_{j=0}^{J} a_j(n) B_{n + j} = 0$ holds for all $n \in \mathbb{N}$, and (iii) $\sum_{k \in \mathbb{Z}} F(n, k) = B_n$ holds for all $0 \le n < N_0 + J$, then $\sum_{k \in \mathbb{Z}} F(n, k) = B_n$ holds for every $n \in \mathbb{N}$.
2. **Elementary integration certification:** Let $(E, D) \supseteq (F, D)$ be a differential field extension, let $f, v_0 \in F$, let $c_1, \dots, c_m \in C_E = \ker(D)$ be constants, and let $u_1, \dots, u_m \in F^\times$ and $\ell_1, \dots, \ell_m \in E$ satisfy $D(\ell_i) = D(u_i)/u_i$ for each $1 \le i \le m$ (or, analytically on a connected open domain $\Omega \subseteq \mathbb{C}$, let $u_i$ be nonvanishing holomorphic functions and $\ell_i$ chosen holomorphic branches with $\ell_i' = u_i'/u_i$ on $\Omega$). If $D(v_0) + \sum_{i=1}^{m} c_i D(u_i)/u_i = f$, then $g = v_0 + \sum_{i=1}^{m} c_i \ell_i$ satisfies $D(g) = f$.
3. **Ore-ideal membership certification:** Let $\mathbb{A}$ be a multivariable Ore algebra acting on a left $\mathbb{A}$-module $\mathcal{F}$, and let $G_1, \dots, G_t \in \mathbb{A}$ generate a left ideal $I \subseteq \mathbb{A}$. If $P, Q_1, \dots, Q_t \in \mathbb{A}$ satisfy the finite non-commutative ring identity $P = \sum_{j=1}^{t} Q_j G_j$, then $P \in I$, and $P \cdot f = 0$ for every $f \in \mathcal{F}$ annihilated by $G_1, \dots, G_t$.

## Remarks

In computer-algebra integration with formal proof checkers (Harrison–Théry 1998; Mahboubi–Sibut-Pinote 2021), these three principles guarantee that an untrusted external computer-algebra system can synthesize candidate certificates $(L, G)$ (with rational certificate $R = G/F$), $(v_0, \{(c_i, u_i)\})$, or $(Q_1, \dots, Q_t)$ while the trusted verifier checks only the finite algebraic conditions above; soundness never relies on completeness or termination of the external search.

## Depends on

- [Multivariable Ore algebra of linear operators](multivariable-ore-algebra.md)
- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Initial-value uniqueness and finite zero-testing for P-recursive sequences](../holonomic-and-p-recursive-theory/precursive-initial-value-uniqueness.md)

## Proof depends on

- [Multivariable Ore algebra of linear operators](multivariable-ore-algebra.md)
- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Initial-value uniqueness and finite zero-testing for P-recursive sequences](../holonomic-and-p-recursive-theory/precursive-initial-value-uniqueness.md)

## Sources

- J. Harrison and L. Théry, "A skeptic's approach to combining HOL and Maple," *J. Autom. Reason.* 21 (1998), 279–294 (§2–§4, certificate-checking paradigm), <https://doi.org/10.1023/A:1006023127567>.
- A. Mahboubi and T. Sibut-Pinote, "A formal proof of the irrationality of $\zeta(3)$," *Log. Methods Comput. Sci.* 17 (2021), no. 1, Paper 16 (§3–§4, certified creative telescoping replay), <https://doi.org/10.23638/LMCS-17(1:16)2021>.
