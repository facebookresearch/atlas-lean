# Exemplar categorization rule with attention-weighted similarity

An exemplar model assigns a probe to a category by comparing it with remembered items. Changing attention to one coordinate alters the distances and can change the category prediction without changing any stored item.

**Definition (Nosofsky 1986).** Let stimuli $S_1, \dots, S_n$ be points $x_i = (x_{i1}, \dots, x_{iN})$ in an $N$-dimensional psychological space, and let a finite nonempty set of stored exemplars be partitioned into categories $C_1, \dots, C_m$. Fix a Minkowski exponent $r \ge 1$, a scale (sensitivity) parameter $0 < c < \infty$, attention weights $0 < w_k < 1$ with $\sum_{k=1}^N w_k = 1$, a similarity exponent $p \in \{1, 2\}$, and response biases $b_J > 0$. The attention-weighted distance between $S_i$ and $S_j$ is

$$
d_{ij} = c \Bigl[\sum_{k=1}^{N} w_k \,\lvert x_{ik} - x_{jk} \rvert^{r}\Bigr]^{1/r},
$$

their similarity is $\eta_{ij} = \exp(-d_{ij}^{\,p})$ (exponential decay for $p = 1$, Gaussian for $p = 2$), and the probability that $S_i$ is classified in category $C_J$ is

$$
P(R_J \mid S_i) = \frac{b_J \sum_{j \in C_J} \eta_{ij}}{\sum_{K=1}^{m} b_K \sum_{k \in C_K} \eta_{ik}}.
$$

Here $j \in C_J$ ranges over the stored exemplars $S_j$ that belong to $C_J$. Multiplying every $b_K$ by the same positive constant leaves $P(R_J \mid S_i)$ unchanged.

The response rule is the context model of Medin and Schaffer (1978); Nosofsky extends it with the attention-weighted metric, in which the weights $w_k$ stretch or shrink the space along its axes. This rule is commonly called the generalized context model.

## Worked example

Take $N = 2$, $r = 1$, $c = 2$, $p = 1$, equal biases, exemplars $(0,0)$ and $(1,0)$ in category $A$ and $(3,0)$ in category $B$, and probe $x = (1,1)$.

With equal attention $w = (0.5, 0.5)$ the distances are $2$, $1$, $3$, so the similarities are $e^{-2} \approx 0.1353$, $e^{-1} \approx 0.3679$ and $e^{-3} \approx 0.0498$, and

$$
P(R_A \mid x) = \frac{0.1353 + 0.3679}{0.1353 + 0.3679 + 0.0498} \approx 0.910.
$$

Shifting attention to the first dimension, $w = (0.9, 0.1)$, gives distances $2$, $0.2$, $3.8$, similarities $0.1353$, $0.8187$, $0.0224$, and $P(R_A \mid x) \approx 0.977$. The first dimension separates the categories, so attending to it raises within-category similarity and lowers between-category similarity, as in Nosofsky's attention-optimization hypothesis.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. M. Nosofsky, "Attention, similarity, and the identification-categorization relationship", *Journal of Experimental Psychology: General* 115(1) (1986), 39–57, doi:10.1037/0096-3445.115.1.39. Section "Identification Model": Minkowski $r$-metric, Eq. (3); exponential and Gaussian similarity functions, Eqs. (4a) and (4b). Section "Categorization Model": response rule, Eq. (5); attention-weighted distance with $0 < c < \infty$, $0 < w_k < 1$, $\sum_k w_k = 1$, Eq. (6); the attention-optimization hypothesis follows Eq. (6).

- [Source text or publication record](https://doi.org/10.1037/0096-3445.115.1.39).
