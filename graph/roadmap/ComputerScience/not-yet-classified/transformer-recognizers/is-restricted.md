# Restricted transformer of dimension $d$

**Restricted transformer of dimension $d$** (Hao, Angluin and Frank, Definition 11). A
generalized transformer with activation values in $\mathbb{Q}^d$ such that
- the input function is $f(\sigma, i, n) = f_e(\sigma) + p(i, n)$ for a token embedding
  $f_e : \alpha \cup \{\$\} \to \mathbb{Q}^d$ and a position embedding
  $p : \mathbb{N} \times \mathbb{N} \to \mathbb{Q}^d$;
- each attention function is $f^{\mathrm{att}}_{k,h}(y, y') = y^\top A_{k,h} y'$ for a matrix
  $A_{k,h} \in \mathbb{Q}^{d \times d}$;
- each activation function, on $y$ and the head outputs $b_1, \dots, b_H$, is computed by a
  feedforward ReLU network on their concatenation in $\mathbb{Q}^{(H+1)d}$;
- the model output function is $g(y) = 1$ exactly when the softmax of the output of a
  feedforward ReLU network $\mathbb{Q}^d \to \mathbb{Q}^2$ at $y$ gives probability at least $1/2$
  to the label $1$.

The source states the last condition as a feedforward ReLU network followed by a softmax layer,
with $g(y) = 1$ "if and only if the output of the network on input $y$ is greater than or equal to
$1/2$"; the two outputs of the network are read here as the scores of the labels $0$ and $1$. The
pooling functions allowed are those of Definition 12 (`IsUHAT`).

## Sources

- Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention transformers: perspectives from circuit complexity", TACL 10 (2022), §4.3, Definition 11, in the numbering of arXiv:2204.06618v1.
