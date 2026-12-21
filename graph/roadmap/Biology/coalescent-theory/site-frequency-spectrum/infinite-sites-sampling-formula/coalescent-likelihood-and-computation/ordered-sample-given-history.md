# The ordered sample given a mutation history

Let $D_n$ be an ordered sample of $n\ge 1$ chromosomes. Write $E$ for the set of types and $n_\alpha$ for the number of entries of type $\alpha$ in $D_n$. A history $H$ records coalescences and mutations back to the most recent common ancestor. In the sampling convention of equation (6.7.2), $H$ specifies the sample multiset and all distinct orderings of that multiset are equally likely. The history is consistent with $D_n$ if its multiplicity of each type $\alpha\in E$ is $n_\alpha$.

For model parameter $\theta$, the conditional probability of the ordered sample is

$$
q_\theta(D_n\mid H)=
\begin{cases}
\displaystyle\frac{\prod_{\alpha:\,n_\alpha>0} n_\alpha!}{n!}, & \text{if }H\text{ is consistent with }D_n,\\
0, & \text{otherwise}.
\end{cases}
$$

## Depends on

None.

## Proof depends on

- [Words of given content are counted by the multinomial coefficient](../../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/card-words-of-content-eq-multinomial.md)

## Sources

- S. Tavaré, Ancestral inference in population genetics, in *Lectures on Probability Theory and Statistics*, Lecture Notes in Math. 1837, Springer, 2004, 1–188, Sections 6.7 (equations (6.7.2), (6.7.4), (6.7.5)) and 9.4 (equation (9.4.1)).
