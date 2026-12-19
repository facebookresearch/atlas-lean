# Collision-free uniform draws avoiding a fixed set

**Lemma (Britton, Section 3.2, Equation (9)).** In a set of $n$ labels, fix a subset $A$ of size $m$, where $1 \le m < n$. For an integer $1 \le k \le n-m$, draw $k$ labels independently and uniformly from the full set. The probability that the drawn labels are pairwise distinct and all lie outside $A$ is

$$\prod_{j=0}^{k-1}\frac{n-m-j}{n}.$$

**Proof.** If the first $j$ draws have avoided $A$ and have not repeated, the next draw must avoid the $m$ labels in $A$ and the $j$ distinct labels already drawn. The conditional probability of doing so is $(n-m-j)/n$. Multiplying these conditional probabilities for $j=0,\ldots,k-1$ gives the formula.

## Sources

- T. Britton, *Stochastic epidemic models: a survey*, Math. Biosci. 225 (2010), 24–35, Section 3.2, Equation (9) and the preceding paragraph. <https://arxiv.org/abs/0910.4443>
