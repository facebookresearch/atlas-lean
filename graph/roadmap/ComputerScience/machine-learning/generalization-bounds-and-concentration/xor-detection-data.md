# XOR detection data and diversity

For an integer $d \ge 4$, split $x \in \{-1,1\}^{2d}$ into consecutive pairs $x_1,\ldots,x_d$. Number the possible pairs as in the XOR detection problem:

$$
p_1=(1,1),\qquad p_2=(1,-1),\qquad p_3=(-1,-1),\qquad p_4=(-1,1).
$$

Write $P_x=\{i : x_j=p_i \text{ for some } 1\le j\le d\}$. The target $f^*(x)$ is $+1$ if $P_x$ contains $1$ or $3$, and $-1$ otherwise.

Let $D$ be a distribution on labelled examples $(x,y)$ with $y=f^*(x)$ and both classes of positive probability. Write $D_+$ and $D_-$ for the conditional laws of the input given $y=+1$ and $y=-1$, respectively. A positive example is **diverse** if it contains all four patterns; a negative example is diverse if it contains both negative patterns. The two diversity probabilities are

$$
p_+ = \Pr_{x\sim D_+}[P_x=\{1,2,3,4\}],\qquad
p_- = \Pr_{x\sim D_-}[P_x=\{2,4\}].
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Brutzkus and A. Globerson, [*Why do Larger Models Generalize Better? A Theoretical Perspective via the XOR Problem*](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b.pdf), ICML 2019, PMLR 97, §4, equation (3), Definition 4.2, footnote 3 and the paragraph following the definition.
