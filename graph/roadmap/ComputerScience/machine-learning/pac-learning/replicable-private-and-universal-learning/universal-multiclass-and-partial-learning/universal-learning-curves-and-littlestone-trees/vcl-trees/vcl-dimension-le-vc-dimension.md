# The VCL dimension is at most the VC dimension

Let $H\subseteq\{0,1\}^X$. Suppose the sizes of the finite subsets of $X$ on which
$H$ realizes every binary labelling are bounded. Write $\mathrm{VC}(H)$ for their
supremum, with value zero if there are no such subsets. Then

$$
\mathrm{VCL}(H)\le\mathrm{VC}(H),
$$

where the left side is defined in [The VCL dimension](vcl-dimension.md).

## Sources

- O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained Distribution-Dependent Learning Curves*, [COLT 2023](https://proceedings.mlr.press/v195/bousquet23a/bousquet23a.pdf), §1.1, item 1, p. 4; [arXiv:2208.14615v2](https://arxiv.org/pdf/2208.14615v2), §1.1, item 1, p. 4. The authors state the inequality for classes of finite VC dimension. The proof is derived here.
