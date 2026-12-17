# Fourier–Taylor norms on products of a strip and a polydisk

For power series in $k$ complex variables whose coefficients are bounded periodic analytic functions on a strip, the weighted sum of the coefficients' supremum norms dominates the supremum of the series over the product of the strip and a polydisk.

Fix $r > 0$, $T > 0$, $\nu > 0$ and integers $k \ge 1$, $d \ge 1$. Give $\mathbb{C}^k$ the maximum norm $\|z\| = \max_{1 \le j \le k} |z_j|$. Multi-indices are $\alpha = (\alpha_1, \dots, \alpha_k) \in \mathbb{N}^k$ with $\mathbb{N} = \{0, 1, 2, \dots\}$, $|\alpha| = \alpha_1 + \dots + \alpha_k$ and $z^\alpha = z_1^{\alpha_1} \cdots z_k^{\alpha_k}$.

**1. Domains and analyticity (Castelli–Lessard–Mireles James 2018, Section 1.1).** The strip and the open polydisk are

$$
A_r := \{ w \in \mathbb{C} : |\operatorname{Im} w| < r \}, \qquad D^k_\nu := \{ z \in \mathbb{C}^k : \|z\| < \nu \}.
$$

A function $\gamma : A_r \to \mathbb{C}^d$ is $T$-periodic if $\gamma(w + T) = \gamma(w)$ for all $w \in A_r$. A function $P : A_r \times D^k_\nu \to \mathbb{C}^d$ is $T$-periodic (in the first variable) if $P(w + T, z) = P(w, z)$ for all $(w, z)$, and analytic if each component is complex differentiable in each variable separately at every point.

**2. Supremum norms (same source, Section 2.1).** For any bounded function $f = (f_1, \dots, f_d) : A_r \to \mathbb{C}^d$, periodic or not, put $\|f\|^\infty_r := \max_{1 \le j \le d} \sup_{w \in A_r} |f_j(w)|$. The set of $f$ whose components are analytic, bounded and $T$-periodic on $A_r$ is a Banach space under this norm, and the same norm is used below for coefficients of any period.

**3. The Fourier–Taylor norm and its supremum bound (same source, Section 2.1).** Let $P : A_r \times D^k_\nu \to \mathbb{C}^d$ be given by a Taylor series $P(w, z) = \sum_{\alpha \in \mathbb{N}^k} a_\alpha(w) z^\alpha$ in $z$, whose coefficients $a_\alpha : A_r \to \mathbb{C}^d$ are bounded analytic functions. Define

$$
\|P\|_{r,\nu} := \sum_{\alpha \in \mathbb{N}^k} \|a_\alpha\|^\infty_r \, \nu^{|\alpha|}, \qquad \|P\|^\infty_{r,\nu} := \max_{1 \le j \le d} \sup_{(w, z) \in A_r \times D^k_\nu} |P_j(w, z)| .
$$

Then $\|P\|^\infty_{r,\nu} \le \|P\|_{r,\nu}$ always, with the convention that the inequality is trivial when $\|P\|_{r,\nu} = \infty$.

**4. Periodic families of analytic tails (same source, Section 2.1).** Fix $N \ge 0$. A $2T$-periodic family of analytic $N$-tails is a function $H(w, z) = \sum_{|\alpha| \ge N+1} h_\alpha(w) z^\alpha$ with $2T$-periodic bounded analytic coefficients $h_\alpha : A_r \to \mathbb{C}^d$, analytic on $A_r \times D^k_\nu$, whose series converges absolutely for $|\operatorname{Im} w| < r$ and $\|z\| < \nu$; for each fixed $w$, all derivatives in $z$ of order at most $N$ vanish at $z = 0$. The space of these families is a Banach space under the norm $\|\cdot\|_{r,\nu}$ and also under the norm $\|\cdot\|^\infty_{r,\nu}$ (in each case on the families whose norm is finite).

**5. Coefficients given by weighted Fourier series (same source, Section 3, Eqs. (50)–(51), and Section 3.2, Remark 12, Eqs. (64)–(65)).** Let $\mu > 1$ and suppose each component of a coefficient $a_\alpha = (a^{(1)}_\alpha, \dots, a^{(d)}_\alpha)$ is a $2T$-periodic Fourier series $a^{(j)}_\alpha(w) = \sum_{m \in \mathbb{Z}} a^{(j)}_{\alpha, m} e^{\pi i m w / T}$ whose coefficient sequence has finite norm $\|a^{(j)}_\alpha\|_{1,\mu} := \sum_{m \in \mathbb{Z}} |a^{(j)}_{\alpha, m}| \mu^{|m|}$. Then, when the strip has half-width $r = T \log(\mu) / \pi$,

$$
\|a_\alpha\|^\infty_r \le \max_{1 \le j \le d} \|a^{(j)}_\alpha\|_{1,\mu} ,
$$

so weighted $\ell^1$ bounds on the Fourier coefficients of the Taylor coefficients control the norm of item 3 on $A_r \times D^k_\nu$.

## Depends on

- [Weighted Fourier convolution algebra and analyticity on strips](weighted-fourier-l1-nu-algebra-and-strips.md)

## Proof depends on

None.

## Sources

- R. Castelli, J.-P. Lessard, and J. D. Mireles James, *Parameterization of invariant manifolds for periodic orbits (II): a posteriori analysis and computer assisted error bounds*, J. Dynam. Differential Equations 30 (2018), 1525–1581, Section 1.1 (strip, polydisk, periodicity and analyticity on $A_r \times D^k_\nu$) and Section 2.1 (the norms $\|\cdot\|^\infty_r$, $\|\cdot\|_{r,\nu}$, $\|\cdot\|^\infty_{r,\nu}$ and periodic families of analytic $N$-tails), Section 3, Eqs. (48)–(51), and Section 3.2, Remark 12, Eqs. (64)–(65), [DOI:10.1007/s10884-017-9609-z](https://doi.org/10.1007/s10884-017-9609-z).
