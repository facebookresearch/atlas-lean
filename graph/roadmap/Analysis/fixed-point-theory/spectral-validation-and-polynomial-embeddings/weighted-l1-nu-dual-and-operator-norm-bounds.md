# Dual norms and weighted column-sum operator bounds on weighted l^1 spaces

The dual of the weighted Fourier space $\ell^1_\nu$ is a weighted supremum space, and the norm of an operator that is a finite matrix on low modes and diagonal on high modes is bounded by the largest weighted column sum of the matrix and the size of the diagonal tail.

Fix a real weight $\nu \ge 1$ and let $\ell^1_\nu$ be the space of complex sequences $(a_k)_{k \in \mathbb{Z}}$ with $\|a\|_\nu = \sum_{k \in \mathbb{Z}} |a_k| \nu^{|k|} < \infty$. Let $\ell^\infty_\nu$ be the space of complex sequences $c = (c_k)_{k \in \mathbb{Z}}$ with

$$
\|c\|^\infty_\nu := \sup_{k \in \mathbb{Z}} \frac{|c_k|}{\nu^{|k|}} < \infty .
$$

**1. Pairing bound (Hungria–Lessard–Mireles James 2016, Lemma 1).** For $a \in \ell^1_\nu$ and $c \in \ell^\infty_\nu$,

$$
\Big| \sum_{k \in \mathbb{Z}} c_k a_k \Big| \le \sum_{k \in \mathbb{Z}} |c_k| |a_k| \le \|c\|^\infty_\nu \, \|a\|_\nu .
$$

**2. Dual space (same source, Theorem 1).** The dual $(\ell^1_\nu)^*$ is isometrically isomorphic to $\ell^\infty_\nu$: every bounded linear functional on $\ell^1_\nu$ is $a \mapsto \sum_k c_k a_k$ for a unique $c \in \ell^\infty_\nu$, and its operator norm equals $\|c\|^\infty_\nu$.

**3. Maps from the scalars (same source, Lemma 2).** A map $l : \mathbb{C} \to \ell^1_\nu$ is bounded and linear if and only if $l(z) = z a$ for all $z \in \mathbb{C}$ and some $a \in \ell^1_\nu$, and then its operator norm equals $\|a\|_\nu$.

**4. Convolution functionals (same source, Lemma 3 and Corollary 2).** For $a \in \ell^1_\nu$ and $k \in \mathbb{Z}$ the map $c \mapsto (a * c)_k$ is a bounded linear functional on $\ell^1_\nu$ whose dual norm is at most $\sup_{m \in \mathbb{Z}} |a_{k-m}| / \nu^{|m|}$.

**5. Eventually diagonal operators (same source, Corollary 1).** Let $N \ge 0$, let $A^{(N)} = (A_{k,n})_{|k|, |n| \le N}$ be a complex $(2N+1) \times (2N+1)$ matrix, and let $(\delta_k)_{|k| > N}$ be complex numbers with $|\delta_k| \le \delta_N$ for all $|k| > N$, for some real $\delta_N > 0$. Define $A : \ell^1_\nu \to \ell^1_\nu$ by $[A a]_k := \sum_{|n| \le N} A_{k,n} a_n$ for $|k| \le N$ and $[A a]_k := \delta_k a_k$ for $|k| > N$. Then $A$ is bounded and

$$
\|A\|_{B(\ell^1_\nu)} \le \max(K, \delta_N), \qquad K := \max_{|n| \le N} \frac{1}{\nu^{|n|}} \sum_{|k| \le N} |A_{k,n}| \, \nu^{|k|} .
$$

**6. Chebyshev variant (van den Berg–Sheombarsing 2021, Section 2.2, Lemma 1).** Let $\nu > 1$ and give the real one-sided Chebyshev space of sequences $(a_k)_{k \ge 0}$ with $a_k \in \mathbb{R}$ the norm $\|a\|_\nu = |a_0| + 2 \sum_{k \ge 1} |a_k| \nu^k$. Let $\varepsilon_0$ be the sequence with $(\varepsilon_0)_0 = 1$ and all other entries $0$, and for $l \ge 1$ let $\varepsilon_l$ be the sequence with $(\varepsilon_l)_l = 1/(2\nu^l)$ and all other entries $0$. These are the positive multiples of the coordinate vectors with norm $1$, the source's corner points of the unit ball (their negatives are extreme points too). Every bounded linear functional $\psi$ on this space has dual norm

$$
\|\psi\|^*_\nu = \sup_{l \ge 0} |\psi(\varepsilon_l)| .
$$

## Depends on

- [Weighted Fourier convolution algebra and analyticity on strips](weighted-fourier-l1-nu-algebra-and-strips.md)
- [Weighted Chebyshev Banach algebra l^1_nu](../radii-polynomial-and-pde-cap/weighted-chebyshev-banach-algebra-l1-nu.md)

## Proof depends on

None.

## Sources

- A. Hungria, J.-P. Lessard, and J. D. Mireles James, *Rigorous numerics for analytic solutions of differential equations: the radii polynomial approach*, Math. Comp. 85(299) (2016), 1427–1459, Section 2.1, Eqs. (2.1)–(2.3), Lemma 1, Theorem 1, Lemma 2, Corollary 1, and Section 4, Lemma 3 and Corollary 2, [DOI:10.1090/mcom/3046](https://doi.org/10.1090/mcom/3046).
- J. B. van den Berg and R. Sheombarsing, *Rigorous numerics for ODEs using Chebyshev series and domain decomposition*, J. Comput. Dyn. 8(3) (2021), 353–401, Section 2.2, Eq. (2.3) and Lemma 1, [DOI:10.3934/jcd.2021015](https://doi.org/10.3934/jcd.2021015).
