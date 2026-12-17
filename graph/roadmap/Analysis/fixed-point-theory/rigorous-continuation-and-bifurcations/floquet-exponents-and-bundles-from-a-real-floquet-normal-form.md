# Lyapunov exponents and stable and unstable bundles from a real Floquet normal form

Once the real Floquet normal form $\Phi(t) = Q(t)e^{Rt}$ of the linearization along a periodic orbit is known, with $R$ diagonalizable, the moduli of the Floquet multipliers are read off from the real parts of the eigenvalues of $R$, and transporting the eigenvectors of $R$ by $Q(\theta)$ gives eigenvectors of the two-period monodromy matrix at every point $\gamma(\theta)$ of the orbit, from which the stable and unstable bundles are assembled.

**Setting.** Let $g \in C^1(\mathbb{R}^n, \mathbb{R}^n)$ and let $\gamma : \mathbb{R} \to \mathbb{R}^n$ be a $\tau$-periodic solution of $\dot{y} = g(y)$, $\tau > 0$, with orbit $\Gamma = \{\gamma(t) : t \in [0, \tau]\}$. For $\theta \in [0, \tau]$ let $\Phi_\theta$ be the principal fundamental matrix solution of the variational equation along $\gamma_\theta(t) := \gamma(t + \theta)$,

$$
\dot{\Phi}_\theta(t) = Dg(\gamma(t + \theta))\, \Phi_\theta(t), \qquad \Phi_\theta(0) = I_n ,
$$

and write $\Phi := \Phi_0$. The monodromy matrix of $\gamma_\theta$ is $\Phi_\theta(\tau)$; its eigenvalues, counted with algebraic multiplicity, are the Floquet multipliers of $\Gamma$, they do not depend on $\theta$, and the Lyapunov exponent of a multiplier $\sigma$ is the real number $l$ with $|\sigma| = e^{l\tau}$. Suppose $R \in \mathbb{R}^{n \times n}$ and $Q \in C^1(\mathbb{R}, \mathbb{R}^{n \times n})$ is $2\tau$-periodic with $Q(0) = I_n$ and $\Phi(t) = Q(t)e^{Rt}$ for all $t$, and that $R$ is diagonalizable over $\mathbb{C}$ with eigenpairs $(\mu_j, v_j)$, $j = 1, \dots, n$, the $v_j$ forming a basis of $\mathbb{C}^n$.

**Theorem (Castelli–Lessard, Lemmas 3.1 and 3.2 and Theorem 3.3 with its proof).**

1. $\Phi_\theta(t) = \Phi(t + \theta)\Phi(\theta)^{-1}$ and $\Phi_\theta(\tau) = \Phi(\theta)\Phi(\tau)\Phi(\theta)^{-1}$; moreover $\Phi(m\tau + t) = \Phi(t)\Phi(\tau)^m$ for all $t \in \mathbb{R}$ and $m \in \mathbb{N}$.
2. $\Phi(\tau)^2 = \Phi(2\tau) = e^{2\tau R}$. Consequently the Floquet multipliers can be labelled $\sigma_1, \dots, \sigma_n$, with algebraic multiplicity, so that $\sigma_j^2 = e^{2\tau\mu_j}$; in particular $|\sigma_j| = e^{\tau \operatorname{Re} \mu_j}$, so the Lyapunov exponents of $\Gamma$ are $l_j = \operatorname{Re} \mu_j$.
3. For every $\theta$, the vector $w_j^\theta := Q(\theta) v_j$ is an eigenvector of the two-period monodromy matrix $\Phi_\theta(2\tau) = \Phi_\theta(\tau)^2 = Q(\theta)e^{2\tau R}Q(\theta)^{-1}$ with eigenvalue $e^{2\tau\mu_j}$, and $\theta \mapsto w_j^\theta$ is a $2\tau$-periodic $C^1$ function.

**Definition (Castelli–Lessard, Definition 6).** Writing $w_j^\theta = a_j^\theta + i b_j^\theta$ with $a_j^\theta, b_j^\theta \in \mathbb{R}^n$, the stable and unstable subspaces at $\gamma(\theta)$ are

$$
E_s^\theta := \operatorname{span}_{\mathbb{R}}\{a_j^\theta, b_j^\theta : \operatorname{Re} \mu_j < 0\}, \qquad E_u^\theta := \operatorname{span}_{\mathbb{R}}\{a_j^\theta, b_j^\theta : \operatorname{Re} \mu_j > 0\},
$$

and the stable and unstable tangent bundles of $\Gamma$ are $E_s := \bigcup_{\theta \in [0, \tau]} \{\gamma(\theta)\} \times E_s^\theta$ and $E_u := \bigcup_{\theta \in [0, \tau]} \{\gamma(\theta)\} \times E_u^\theta$.

By item 2, $\operatorname{Re} \mu_j < 0$ exactly when $|\sigma_j| < 1$, so the bundles are determined by $R$, its eigenvectors and the function $Q$ alone; a [validated Floquet normal form](validated-floquet-normal-forms.md) together with validated eigenpairs of $R$ therefore encloses them rigorously.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Real Floquet factorization with twice the period](../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/real-floquet-factorization-with-twice-the-period.md)

## Proof depends on

- [Shift invariance of the principal matrix solution of a periodic linear system](../../ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/principal-matrix-solution-of-a-periodic-system-is-shift-invariant.md)

## Sources

- R. Castelli and J.-P. Lessard, *Rigorous numerics in Floquet theory: computing stable and unstable bundles of periodic orbits*, SIAM J. Appl. Dyn. Syst. 12(1) (2013), 204–245, Section 3, (46)–(51), Definitions 2–6, Lemmas 3.1 and 3.2, and Theorem 3.3 with its proof (the identities $\Phi(2\tau) = e^{2\tau R}$ and $\Phi_\theta(2\tau) Q(\theta) v_j = e^{2\tau\mu_j} Q(\theta) v_j$), [DOI:10.1137/120873960](https://doi.org/10.1137/120873960). Numbering follows the authors' version of the article.
