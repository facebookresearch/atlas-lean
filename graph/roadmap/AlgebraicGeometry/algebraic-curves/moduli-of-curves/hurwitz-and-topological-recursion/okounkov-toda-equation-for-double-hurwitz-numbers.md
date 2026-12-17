# Okounkov's 2D Toda hierarchy theorem for double Hurwitz numbers

Okounkov's theorem proves that the generating function of disconnected double Hurwitz numbers in two sets of power-sum variables $\mathbf{p}, \mathbf{q}$ is a $\tau$-function of the 2D Toda lattice hierarchy (and in particular a KP $\tau$-function in each variable set separately).

Define the disconnected double Hurwitz generating function with degree parameter $Q$, branch-point parameter $u$, and two sequences of rescaled variables $t_k = p_k / k$, $s_k = q_k / k$ ($k \ge 1$):

$$\tau_{\mathrm{DH}}(\mathbf{t}, \mathbf{s}; u, Q) := \sum_{d \ge 0} Q^d \sum_{r \ge 0} \frac{u^r}{r!} \sum_{\mu, \nu \vdash d} H^\bullet_r(\mu, \nu) \, p_\mu q_\nu = \sum_{\lambda} Q^{|\lambda|} e^{u f_2(\lambda)} s_\lambda(\mathbf{t}) s_\lambda(\mathbf{s}).$$

**Theorem (Okounkov 2000).** Under the boson–fermion correspondence on the charge-$0$ infinite wedge space $\Lambda^{\frac{\infty}{2}}_0 V$, the series $\tau_{\mathrm{DH}}(\mathbf{t}, \mathbf{s}; u, Q)$ equals the vacuum expectation value

$$\tau_{\mathrm{DH}}(\mathbf{t}, \mathbf{s}; u, Q) = \langle 0 | e^{\sum_{k \ge 1} t_k \alpha_k} \, Q^{H} e^{u \mathcal{F}_2} \, e^{\sum_{k \ge 1} s_k \alpha_{-k}} | 0 \rangle,$$

where $\mathcal{F}_2 = \sum_{k \in \mathbb{Z} + \frac{1}{2}} \frac{k^2}{2} {:}\psi_k \psi^*_k{:}$ is the diagonal quadratic fermion operator with eigenvalue $f_2(\lambda)$ on $|\lambda\rangle$. Because $Q^H e^{u \mathcal{F}_2}$ lies in the group $\widehat{\mathrm{GL}}_\infty$, $\tau_{\mathrm{DH}}$ is a $\tau$-function of the 2D Toda lattice hierarchy (and specializing $s_k = \delta_{k,1}$ shows that the simple Hurwitz generating function $H^\bullet(u; \mathbf{p})$ is a KP $\tau$-function).

## Depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Burnside–Frobenius character formula for simple and double Hurwitz numbers](burnside-frobenius-character-formula-for-hurwitz-numbers.md)

## Proof depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Burnside–Frobenius character formula for simple and double Hurwitz numbers](burnside-frobenius-character-formula-for-hurwitz-numbers.md)
- [Goulden–Jackson cut-and-join operator and PDE for Hurwitz numbers](goulden-jackson-cut-and-join-equation.md)
- [Cycle](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/cycle.md)
- [Transposition](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md)

## Expansion

- Prove that $s_\lambda = \frac{1}{d!} \sum_{|\mu| = d} \chi^\lambda(C_\mu) \, |C_\mu| \, p_\mu$ for every partition $\lambda$ of $d$, where $C_\mu$ is the conjugacy class of the permutations in $S(d)$ whose disjoint [cycles](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/cycle.md) have lengths $\mu_1, \mu_2, \dots$ (used without proof in Okounkov, 2000, arXiv:math/0004128v1, Section 2.2, citing I. G. Macdonald, *Symmetric functions and Hall polynomials*, 1995).
- Prove that $\sum_{d \ge 0} Q^d \sum_{\mu, \nu \vdash d} p_\mu q_\nu \operatorname{Cov}_d(C_\mu, C_\nu, C_1, \dots, C_s) = \sum_\lambda Q^{|\lambda|} s_\lambda(\mathbf p) s_\lambda(\mathbf q) \prod_{i=1}^s f_{C_i}(\lambda)$ (Okounkov, 2000, arXiv:math/0004128v1, Section 2.2, equation (3)).
- Define $f_2(\lambda) = |C_{(2)}| \, \chi^\lambda(C_{(2)}) / \dim \lambda$ for the class $C_{(2)}$ of [transpositions](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md) in $S(|\lambda|)$ (Okounkov, 2000, arXiv:math/0004128v1, Section 2.4).
- Prove that $f_2(\lambda) = \frac12 \sum_{i \ge 1} \bigl[ (\lambda_i - i + \frac12)^2 - (-i + \frac12)^2 \bigr]$ (stated without proof in Okounkov, 2000, arXiv:math/0004128v1, Section 2.4, equation (5)).
- Prove that $f_2(\lambda) = \sum_{k \in S(\lambda)_+} \frac{k^2}{2} - \sum_{k \in S(\lambda)_-} \frac{k^2}{2}$, where $S(\lambda) = \{\lambda_i - i + \frac12\}_{i \ge 1}$, $S_+ = S \setminus (\mathbb{Z}_{\le 0} - \frac12)$ and $S_- = (\mathbb{Z}_{\le 0} - \frac12) \setminus S$ (used without proof in Okounkov, 2000, arXiv:math/0004128v1, Section 2.4, equation (6), citing S. Bloch and A. Okounkov, *The character of the infinite wedge representation*, 2000, Section 5).
- Prove that $\mathcal{F}_2 v_\lambda = f_2(\lambda) v_\lambda$ for the basis vector $v_\lambda = s_1 \wedge s_2 \wedge \cdots$, $\{s_1, s_2, \dots\} = S(\lambda)$, of $\Lambda^{\frac{\infty}{2}}_0 V$ (stated without proof in Okounkov, 2000, arXiv:math/0004128v1, Section 2.5).
- Prove that $e^{\sum_{k \ge 1} s_k \alpha_{-k}} |0\rangle = \sum_\lambda s_\lambda(\mathbf{s}) v_\lambda$, that $\langle 0 | e^{\sum_{k \ge 1} t_k \alpha_k} v_\lambda = s_\lambda(\mathbf{t})$, and that the energy operator $H$ acts by $H v_\lambda = |\lambda| v_\lambda$ (used without proof in Okounkov, 2000, arXiv:math/0004128v1, Section 2.5, citing A. Okounkov, *Infinite wedge and random partitions*, 1999).
- Prove that every operator $\xi = \psi_i \psi_j^*$ satisfies $[\xi \otimes 1 + 1 \otimes \xi, \Omega] = 0$ for $\Omega = \sum_k \psi_k \otimes \psi_k^*$ (stated without proof in Okounkov, 2000, arXiv:math/0004128v1, Section 2.6).
- Prove that $Q^H e^{u \mathcal{F}_2} \otimes Q^H e^{u \mathcal{F}_2}$ commutes with $\Omega$ (Okounkov, 2000, arXiv:math/0004128v1, Section 2.6).
- Prove that for an operator $G$ such that $G \otimes G$ commutes with $\Omega$, the matrix elements $\tau_n = \langle \Gamma_+ G \Gamma_- v_n, v_n \rangle$, $n \in \mathbb{Z}$, with $v_n$ the vacuum vector of charge $n$ and $\Gamma_+ = e^{\sum_{k \ge 1} t_k \alpha_k}$, $\Gamma_- = e^{\sum_{k \ge 1} s_k \alpha_{-k}}$, form a sequence of $\tau$-functions of the 2D Toda lattice hierarchy (used without proof in Okounkov, 2000, arXiv:math/0004128v1, Section 2.6, citing K. Ueno and K. Takasaki, *Toda lattice hierarchy*, 1984).
- Prove that a $\tau$-function of the 2D Toda lattice hierarchy is a KP $\tau$-function in each of its two sets of variables (not covered in Okounkov, 2000, arXiv:math/0004128v1, Section 2).
- Prove that the specialization $s_k = \delta_{k,1}$ of $\tau_{\mathrm{DH}}$ equals the simple Hurwitz generating function $H^\bullet(u; \mathbf{p})$ (not covered in Okounkov, 2000, arXiv:math/0004128v1, Section 2).

## Sources

- A. Okounkov, *Toda equations for Hurwitz numbers*, Math. Res. Lett. 7 (2000), Theorem 1, pp. 447–453, [https://doi.org/10.4310/MRL.2000.v7.n4.a10](https://doi.org/10.4310/MRL.2000.v7.n4.a10).
- M. Kazarian, *KP hierarchy for Hodge integrals*, Adv. Math. 221 (2009), §2, pp. 1–21, [https://doi.org/10.1016/j.aim.2008.10.017](https://doi.org/10.1016/j.aim.2008.10.017).
- arXiv:math/0004128v1 (2000), read; published as A. Okounkov, *Toda equations for Hurwitz numbers*, Math. Res. Lett. 7 (2000), 447–453. The step locators follow the arXiv version.
