# Generating functions for overlapping Markov pattern counts

Use the [stationary text and weighted autocorrelation polynomial](weighted-markov-pattern-autocorrelation.md) with primitive transition matrix $P$ and $p=\Pr(H)>0$. Let $O_n$ count occurrences in the first $n$ letters; $O_n=0$ for $n<m$. Let $\Pi$ have each row equal to $\pi$ and set $Q=P-\Pi$. With empty products interpreted as $1$, define

$$
F_H(z)=\frac{[Q(I-zQ)^{-1}]_{h_m,h_1}}{\pi_{h_1}},\qquad
D_H(z)=(1-z)A_H(z)+z^m p\bigl(1+(1-z)F_H(z)\bigr).
$$

As formal power series in $z$, the generating functions of the first occurrence end time, the next gap conditional on an occurrence, and the survival probabilities of that gap are, respectively,

$$R(z)=\frac{z^m p}{D_H(z)},\quad M_H(z)=1+\frac{z-1}{D_H(z)},\quad U_H(z)=\frac{1}{D_H(z)}.$$

For a fixed $r\ge1$, $T^{(r)}(z)=\sum_{n\ge0}\Pr(O_n=r)z^n=R(z)M_H(z)^{r-1}U_H(z)$. The bivariate series restricted to positive counts is $\sum_{r\ge1}u^r T^{(r)}(z)=R(z)U_H(z)u/(1-uM_H(z))$. To include zero counts, add $T^{(0)}(z)=(1-R(z))/(1-z)$, the first-occurrence survival series. In the Bernoulli model $P=\Pi$ and $F_H=0$.

## Depends on

- [Weighted autocorrelation of a pattern in a Markov text](weighted-markov-pattern-autocorrelation.md)

## Proof depends on

- [Stationary distribution of a primitive chain has full support](../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/stationary-pos.md)

## Proof

Given an occurrence ending now, a later occurrence ending at a shift $j\ge m$ is separated by $j-m+1$ transitions from $h_m$ to its initial letter $h_1$. Its conditional probability is $p(P^{j-m+1})_{h_m,h_1}/\pi_{h_1}$. For $j<m$ the probability is the overlap weight $a_j$. Thus the series $C(z)$ summing these conditional probabilities, including shift zero, is $A_H(z)+z^m p/(1-z)+z^m pF_H(z)=D_H(z)/(1-z)$, by $P^k=\Pi+Q^k$ for $k\ge1$.

At each occurrence the previous $m$ letters are exactly $H$. The first-order Markov property restarted at the next occurrence therefore gives the same gap law, even for overlapping occurrences. Decomposing a later end time by the first such gap gives $C=1+M_H C$. Starting instead at the beginning of the text gives $RC=pz^m/(1-z)$ by stationarity. The survival series is $(1-M_H)/(1-z)$. The first end, $r-1$ subsequent gaps and survival to the end of the text yield the stated coefficient formula.

## Sources

- M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian Sequence*, Algorithmica 22 (1998), 631–649, Theorem 2.1, equations (6)–(12), and §§3.1–3.2, <https://doi.org/10.1007/PL00009244> ([author copy](https://www.cs.purdue.edu/homes/spa/papers/frequency.ps)). The source's positive-count convention in equation (5) is kept separate from the zero-count term.
