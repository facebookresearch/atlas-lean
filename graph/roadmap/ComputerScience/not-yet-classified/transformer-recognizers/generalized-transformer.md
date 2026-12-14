# Generalized transformer

**Generalized transformer** (Hao, Angluin and Frank, Definition 7). A generalized transformer
with $K$ layers and $H$ attention heads over the alphabet $\alpha$ and the set $A$ of activation
values consists of an input function
$f : (\alpha \cup \{\$\}) \times \mathbb{N} \times \mathbb{N} \to A$, attention functions
$f^{\mathrm{att}}_{k,h} : A \times A \to \mathbb{R}$, a pooling function, activation functions
$f^{\mathrm{act}}_k : A^{H+1} \to A$ and a model output function $g : A \to \{0, 1\}$.

The pooling function here also receives the position $i$ whose row it pools. Definition 7's
pooling functions $A^* \times \mathbb{R}^* \to A$ are those that ignore it; the masked versions of
Definition 12 use it.

## Sources

- Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention transformers: perspectives from circuit complexity", TACL 10 (2022), §4.1, Definition 7, in the numbering of arXiv:2204.06618v1.
