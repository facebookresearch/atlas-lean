# Mod-minimizer density via the anchor position

This page relates the density of the mod-minimizer to its anchor. It answers how the expected fraction of sampled $k$-mers can be read off from the position of the smallest $t$-mer in a context of two consecutive windows of a random string.

**Setting.** Fix an alphabet $\Sigma$ of size $\sigma$, a window size $w \ge 1$ and a $k$-mer length $k$. A window is a string of $\ell = w+k-1$ characters, containing $w$ consecutive $k$-mers. A sampling scheme $f:\Sigma^{\ell}\to\{0,\dots,w-1\}$ selects one $k$-mer start in every window; it is a *forward* scheme if, along a string, the absolute selected position never decreases from one window to the next. The *density* of $f$ is the expected fraction of distinct selected $k$-mers on a uniformly random string, that is, a string of i.i.d. uniformly random characters of $\Sigma$, in the limit where its length tends to infinity. Two windows $W, W'$ of a string are consecutive when $W'$ starts one character after $W$. A context of two consecutive windows is the string of $w+k$ characters that they cover together. For integers $x$ and $y$, $x \bmod w$ is the remainder of $x$ divided by $w$, and $y \equiv 0 \pmod w$ means that $w$ divides $y$.

**Mod-minimizer.** Choose $r \le k$ and set $t = r + ((k-r) \bmod w)$, so that $r \le t \le k$ and $t \equiv k \pmod w$. An order $\mathcal{O}_t$ on $t$-mers is a function $\mathcal{O}_t:\Sigma^{t}\to\mathbb{R}$; a $t$-mer $x$ is smaller than $y$ when $\mathcal{O}_t(x) < \mathcal{O}_t(y)$, and among equal $t$-mers the leftmost is taken. Let $A:\Sigma^{\ell}\to\{0,\dots,w+k-t-1\}$ be an anchor scheme on $t$-mers, i.e. a sampling scheme for windows of $w+k-t$ consecutive $t$-mers. The extended mod-minimizer selects, in a window whose anchor is the $t$-mer at position $x = A(\text{window})$, the $k$-mer at position $x \bmod w$. When $A$ selects the smallest $t$-mer under $\mathcal{O}_t$, this scheme is the mod-minimizer.

**Theorem.** If $A$ selects the smallest $t$-mer under a fixed order $\mathcal{O}_t$, then the density of the mod-minimizer equals the probability that, in a context of two consecutive windows (a uniformly random string of $w+k$ characters, containing $w+k-t+1$ $t$-mers), the smallest $t$-mer of the context sits at a position $y$ with $y \equiv 0 \pmod w$.

## Expansion

Because $A$ is forward, a new $k$-mer is sampled exactly when the two consecutive windows $W, W'$ select different $k$-mers. Let $y \in \{0,\dots,w+k-t\}$ be the position of the smallest $t$-mer of the two-window context; $w+k-t$ is divisible by $w$ because $t \equiv k \pmod w$. If $y \not\equiv 0 \pmod w$ then $0 < y < w+k-t$, both windows share the anchor, and the selected positions $y \bmod w$ and $((y-1) \bmod w) + 1$ name the same absolute $k$-mer. If $y \equiv 0 \pmod w$ the anchor is the first or last $t$-mer of the context, it lies in only one window, and the sampled $k$-mer changes.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", Algorithms for Molecular Biology 20 (2025) 4, Theorem 1, <https://doi.org/10.1186/s13015-025-00270-0>, PMCID PMC11912762.
