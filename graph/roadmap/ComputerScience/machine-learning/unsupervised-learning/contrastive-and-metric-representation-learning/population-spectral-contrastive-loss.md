# Population spectral contrastive loss

Use the input law $P$ and augmentation laws $A$ of the population augmentation graph on $X$. Draw $z,z'$ independently from $P$. Conditional on these inputs, draw $x,x^+$ independently from $A(\cdot\mid z)$ and $x'$ independently of both from $A(\cdot\mid z')$. Thus the positive pair $(x,x^+)$ shares an input, while the negative pair $(x,x')$ consists of independent draws. The draw $x'$ may coincide with $x$ or with $x^+$.

For an integer $k\ge 1$ and a map $f:X\to\mathbb R^k$, the population spectral contrastive loss is

$$
\mathcal L(f)=-2\,\mathbb E\big[f(x)^\top f(x^+)\big]
+\mathbb E\big[(f(x)^\top f(x'))^2\big].
$$

## Depends on

- [Population augmentation graph](population-augmentation-graph.md)

## Proof depends on

None.

## Sources

- J. Z. HaoChen, C. Wei, A. Gaidon and T. Ma, [*Provable Guarantees for Self-Supervised Deep Learning with Spectral Contrastive Loss*](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Paper.pdf), Advances in Neural Information Processing Systems 34 (2021), §3.2, pair sampling and footnote 3 on p. 5, Lemma 3.2, equation (6) on p. 6.
