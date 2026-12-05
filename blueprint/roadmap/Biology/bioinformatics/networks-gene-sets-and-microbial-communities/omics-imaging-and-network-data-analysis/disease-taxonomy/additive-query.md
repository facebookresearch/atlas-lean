# Additive queries preserved by an atomic crosswalk

Let $f:I\to K$ be a total function between finite sets of atomic categories and $T_f$ its histogram map. Fix integer weights $w:I\to\mathbb Z$. The old query $Q_w(n)=\sum_{i\in I}w(i)n(i)$, on **all** nonnegative integer histograms, can be answered from $T_fn$ alone if and only if

$$
\forall i,j\in I,\quad f(i)=f(j)\ \Longrightarrow\ w(i)=w(j).
$$

Here “can be answered” means there exists a function $h$ on the attainable coarse histograms with $Q_w(n)=h(T_fn)$ for every $n$. The recovering function is unique on those histograms. Under the stated condition it extends to an additive function from all coarse histograms $\mathbb N^K$ to $\mathbb Z$.

## Proof idea

For necessity, test the unit histograms at $i$ and $j$. If they map to the same bin, their coarse vectors agree; their old answers are $w(i)$ and $w(j)$. For sufficiency, give each occupied target fiber its common weight and each unused target weight zero. Regroup the finite sum by target to obtain the coarse weighted sum. Uniqueness on the image follows because every such vector has a preimage. Nothing forces the weights on unused targets.

## Work it out

Merge the first and third coordinates of $(a,b,x)$ and keep the second. Weights $(1,0,1)$ survive; $(0,1,1)$ do not. Remove the hypothesis that **all** old histograms are admissible: on the restricted population $x=0$, the latter query is just $b$, even though the first and third weights differ. The unit histogram in the third coordinate, essential to the necessity proof, is no longer admissible.

## Depends on

- [A crosswalk on atomic categories](atomic-crosswalk.md)

## Proof depends on

- [A crosswalk on atomic categories](atomic-crosswalk.md)

## Sources

- Tanaka, [Reading 18, “Well-definedness,” Proposition 18.1.1](https://www.hiroleetanaka.com/pdfs/2025-01-spring-3330-reading-18.pdf): functions on a quotient are exactly functions constant on equivalence classes. Apply it to histograms equivalent when their images agree.
- Lehman, Leighton and Meyer, [*Mathematics for Computer Science*, Fall 2010, §11.2.3, Rule 11.2.2, “The Sum Rule”](https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/fd14182dfb1a679eda5cbd38c48c8bb5_MIT6_042JF10_chap11.pdf): disjoint-fiber summation. The unit-histogram test specializes the quotient criterion to the displayed additive queries.
