# Power-of-two normalization preserves the Pellet test

Let $P\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $b_n$. There exists an integer $q$ such that $Q(X)=2^qP(X)$ has leading coefficient of modulus in $(1/4,1]$ and has the same multiset of roots as $P$. For this same $q$, for every $m\in\mathbb C$, $r>0$, integer $k\in\{0,\ldots,n\}$, and real $K\ge1$, the strict Pellet comparison on the open disk $\Delta=\{z\in\mathbb C:|z-m|<r\}$ satisfies

$$
T_k(\Delta,K,P)\quad\Longleftrightarrow\quad T_k(\Delta,K,Q).
$$

## Depends on

- [The strict coefficient test on a disk](coefficient-test.md)

## Proof depends on

- [Moving the coefficient test to the unit disk](unit-disk-test.md)

## Proof sketch

Take $q=-\lceil\log_2|b_n|\rceil$, so $1/2<2^q|b_n|\le1$. Multiplication by the nonzero scalar $2^q$ preserves every root and its multiplicity. By moving the test to the unit disk, the comparison for $P$ is a comparison of the coefficient moduli of $P(m+rX)$, and likewise for $Q$. Since $Q(m+rX)=2^qP(m+rX)$, both sides of the strict coefficient inequality are multiplied by the same positive number $2^q$.

## Remarks

The citation is to version 4 of the arXiv preprint, not the journal version.

## Sources

- R. Becker, M. Sagraloff, V. Sharma, and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4) (2016), normalization remark following equation (1), p. 4; unit-disk equivalence, p. 13; discussion of the strict comparison in equation (3), §3.3, p. 16.
