# The VCL dimension

For a class $H\subseteq\{0,1\}^X$, the **Vapnik–Chervonenkis–Littlestone dimension**
$\mathrm{VCL}(H)$ is the supremum in $\mathbb{N}\cup\{\infty\}$ of the nonnegative
integers $k$ for which $H$ shatters an infinite $k$-VCL tree, in the sense of
[Shattering a fixed-width VCL tree](fixed-width-vcl-tree.md). This is the largest
such width when the set is nonempty and bounded, $0$ for the empty set of widths
and $\infty$ for unbounded widths.

## Sources

- O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained Distribution-Dependent Learning Curves*, [COLT 2023](https://proceedings.mlr.press/v195/bousquet23a/bousquet23a.pdf), Definition 24, p. 16; [arXiv:2208.14615v2](https://arxiv.org/pdf/2208.14615v2), Definition 2.14, p. 11. The authors give the largest width, with zero when no infinite tree of width one is shattered and infinity for unbounded widths. Here the definition uses the extended natural supremum.
