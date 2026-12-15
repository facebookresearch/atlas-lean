# Conformal radii at computable rotation numbers

Let $\theta$ be a real number and $P_\theta(z) = z^2 + e^{2\pi i\theta} z$. If $\theta$ is a Brjuno number, let $\Delta_\theta$ be its Siegel disk and $r(\theta)$ the conformal radius of $\Delta_\theta$; if $\theta$ is not a Brjuno number, set $r(\theta) = 0$. Let $r_{\sup} = \sup_\theta r(\theta)$, the supremum over all real $\theta$, and let $J_\theta$ be the Julia set of $P_\theta$, that is, the boundary of the set of $z \in \mathbb{C}$ whose orbits under $P_\theta$ stay bounded.

A real number $\alpha$ is *computable* if there is a computable function $\phi: \mathbb{N} \to \mathbb{Z}$ (with $\mathbb{N} = \{1, 2, \dots\}$) such that $|\alpha - \frac{\phi(n)}{2^n}| < 2^{-n}$ for all $n$.

Let $r \in (0, r_{\sup})$ be a real number. Then $r = r(\theta)$ is the conformal radius of a Siegel disk of $P_\theta$ for some computable number $\theta$ if and only if $r$ is [right-computable](right-computable-reals.md).

## Depends on

- [Right-computable real numbers](right-computable-reals.md)

## Proof depends on

None.

## Expansion

- Define the Siegel disk $\Delta_\theta$ of $P_\theta$ (Braverman and Yampolsky, Section 3).
- Define a Brjuno number (Braverman and Yampolsky, Section 3).
- Define the conformal radius of a pointed domain (Braverman and Yampolsky, Section 3).
- Define the Yoccoz Brjuno function $\Phi(\theta) = \sum_{n\ge1} \theta_1\theta_2\cdots\theta_{n-1}\log(1/\theta_n)$, where for irrational $\theta$ we take $\theta_1 = \{\theta\}$ and $\theta_{n+1} = \{1/\theta_n\}$ (Braverman and Yampolsky, Section 3).
- Prove that for a computable Brjuno number $\theta$, the union $H_n$ of the repelling periodic orbits of $P_\theta$ with periods $1, \dots, n$ can be approximated by dyadic complex points to any prescribed precision (Braverman and Yampolsky, proof of the "only if" direction of Theorem 6.6).
- Prove that repelling periodic orbits are dense in $J_\theta$ (used without proof in Braverman and Yampolsky, proof of the "only if" direction of Theorem 6.6).
- For computable Brjuno $\theta$, construct uniformly computable rational upper bounds tending to $r(\theta)$, then take running minima to get a nonincreasing sequence with that limit (Braverman and Yampolsky, proof of the only-if direction of Theorem 6.6).
- Prove that $r_{\sup}$ equals the supremum of $r(\theta)$ over the $\theta$ whose continued fraction expansion has only finitely many terms different from $1$ (Braverman and Yampolsky, Lemma 6.12).
- Prove that for an initial segment $I = [a_0, \dots, a_n]$, $\omega = [a_0, \dots, a_n, 1, 1, \dots]$, $m_0 > 0$ and computable $0<2\varepsilon<r(\omega)$, one can uniformly compute $m > m_0$ and integers $t$ and $N$ such that $\beta = [a_0, \dots, a_n, 1, \dots, 1, N, 1, 1, \dots]$, with $N$ in position $n + m$, satisfies $r(\omega) - 2\varepsilon < r(\beta) < r(\omega) - \varepsilon$ and $\Phi(\beta) > \Phi(\omega)$, and every extension $\gamma$ of $[a_0, \dots, a_n, 1, \dots, 1, N, 1, \dots, 1]$ (with $t$ further terms $1$) satisfies $\Phi(\gamma) > \Phi(\omega) - 2^{-n}$ (Braverman and Yampolsky, Lemma 6.11).
- Start with a computable nonincreasing sequence $r_n\searrow r$ where $0<r<r_{\sup}$. Choose a computable $\varepsilon>0$ and an index $s$ such that $r_s<r_{\sup}-2\varepsilon$. Start above $r_s+\varepsilon$ with an eventually all-ones continued fraction as in Lemma 6.12. By successive decreases as in Lemma 6.11 choose an eventually all-ones $\gamma_0$ with $r_s+\varepsilon/2<r(\gamma_0)<r_s+\varepsilon$. At each step $k\ge1$ extend the previous prefix so that $\gamma_k=[I_k,1,1,\ldots]$ satisfies $r_{s+k}+2^{-(k+1)}\varepsilon<r(\gamma_k)<r_{s+k}+2^{-k}\varepsilon$ and $\Phi(\gamma_k)>\Phi(\gamma_{k-1})$. At initialization and after each change, apply tail control again at the **new** $\gamma_k$: lengthen the prefix with ones to at least $k$ terms and far enough that every extension $\beta$ of $I_k$ satisfies $\Phi(\beta)>\Phi(\gamma_k)-2^{-k}$. The estimate at the preceding prefix alone controls only the preceding value (Braverman and Yampolsky, proof of the if direction of Theorem 6.6).
- Prove that $\theta = \lim_{k\to\infty} \gamma_k$ is computable (Braverman and Yampolsky, proof of the "if" direction of Theorem 6.6).
- Prove that for $\theta = \lim_{k\to\infty} \gamma_k$, $r(\theta) = \lim_{k\to\infty} r(\gamma_k) = r$ (Braverman and Yampolsky, Lemma 6.13).

## Sources

- M. Braverman and M. Yampolsky, "Computability of Julia sets", Moscow Mathematical Journal 8 (2008), no. 2, 185–231, https://doi.org/10.17323/1609-4514-2008-8-2-185-231; read in arXiv:math/0610340v2 (Proposition 5.3, Theorem 6.6 with the proofs of both directions, and Lemmas 6.11–6.13, in Sections 5 and 6 of arXiv:math/0610340v2).
