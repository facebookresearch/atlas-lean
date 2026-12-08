# Closed-form density of the random mod-minimizer

This page gives an explicit formula for the density of the extended mod-minimizer when its anchor is the random minimizer on $t$-mers. It also answers how this density behaves when the window size is fixed and the $k$-mer length grows.

**Setting.** Fix an alphabet $\Sigma$ of size $\sigma$, a window size $w \ge 1$ and a $k$-mer length $k$. A window is a string of $\ell = w+k-1$ characters, containing $w$ consecutive $k$-mers. A sampling scheme $f:\Sigma^{\ell}\to\{0,\dots,w-1\}$ selects one $k$-mer start in every window. The *density* of $f$ is the expected fraction of distinct selected $k$-mers on a uniformly random string, that is, a string of i.i.d. uniformly random characters of $\Sigma$, in the limit where its length tends to infinity; every scheme has density at least $1/w$. For integers $x$ and $y$, $x \bmod w$ is the remainder of $x$ divided by $w$, and $t \equiv k \pmod w$ means that $w$ divides $k-t$. The term $o(1/(w+k-1))$ is a quantity whose ratio to $1/(w+k-1)$ tends to $0$ as $w+k-1 \to \infty$.

**Extended mod-minimizer.** Choose $r \le k$ and set $t = r + ((k-r) \bmod w)$, so that $r \le t \le k$ and $t \equiv k \pmod w$. Let $A:\Sigma^{\ell}\to\{0,\dots,w+k-t-1\}$ be an anchor scheme on $t$-mers, i.e. a sampling scheme for windows of $w+k-t$ consecutive $t$-mers. The extended mod-minimizer selects, in a window whose anchor is the $t$-mer at position $x = A(\text{window})$, the $k$-mer at position $x \bmod w$. The random minimizer is the anchor that selects the smallest $t$-mer under a uniformly random order on $t$-mers.

**Lemma 1.** Lemma 1 is the bound on [Unique t-mers in a random window](unique-t-mers-in-a-random-window.md). Its hypothesis is that $t > (3+\epsilon)\log_\sigma(w+k-1)$ for some $\epsilon > 0$.

**Theorem.** If $t \equiv k \pmod w$ satisfies the hypothesis of Lemma 1 and $A$ is the random minimizer, the density of the extended mod-minimizer is

$$\frac{2 + \frac{k-t}{w}}{w+k-t+1} + o\!\left(\frac{1}{w+k-1}\right).$$

In particular, for fixed $w$, if $k \to \infty$ and $k-t \to \infty$, the density tends to the lower bound $1/w$.

## Expansion

By [Mod-minimizer density via the anchor position](mod-minimizer-density-via-the-anchor-position.md), the density is the probability that the smallest $t$-mer of a two-window context sits at a position that is a multiple of $w$. When the smallest $t$-mer of the context is unique its position is uniform on the $w+k-t+1$ candidates, of which $1 + (w+k-t)/w = 2 + (k-t)/w$ are multiples of $w$; Lemma 1 bounds the contribution of ties by $o(1/(w+k-1))$. Letting $k \to \infty$ with $k-t \to \infty$ along $t \equiv k \pmod w$ gives numerator $\approx (k-t)/w$ and denominator $\approx k-t$. The condition $k-t \to \infty$ is needed, because the choice $r = t = k$ keeps $k-t = 0$, and then the formula gives $2/(w+1)$.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", Algorithms for Molecular Biology 20 (2025) 4, Theorem 2, <https://doi.org/10.1186/s13015-025-00270-0>, PMCID PMC11912762.
