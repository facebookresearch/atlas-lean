# Optimal auctions with finite value sets

A single item is sold to $n$ bidders whose values are independent, bidder $i$'s value taking finitely many values $v_{i,1} < \dots < v_{i,K_i}$ in $[0, \infty)$, each with positive probability $f_i(v_{i,k})$. A direct auction gives bidder $i$ the item with probability $a_i(\mathbf v) \ge 0$, with $\sum_i a_i(\mathbf v) \le 1$, and charges $p_i(\mathbf v)$. It is *DSIC* if truthful reporting is a dominant strategy and every bidder's ex post utility is nonnegative, and *BIC* if truthful reporting maximizes each bidder's interim expected utility and every interim utility is nonnegative. The *local downward constraint* of value $v_{i,k}$ against $\mathbf v_{-i}$ says that $v_{i,k}$ does not gain by reporting $v_{i,k-1}$, or, for $k = 1$, by not participating. The *virtual value* of $v_{i,k}$ is

$$
\varphi_i(v_{i,k}) = v_{i,k} - (v_{i,k+1} - v_{i,k}) \frac{1 - F_i(v_{i,k})}{f_i(v_{i,k})},
$$

with $F_i$ the distribution function. Suppose every $\varphi_i$ is increasing in $k$. Then:

1. the deterministic DSIC auction that gives the item to a bidder with a largest nonnegative virtual value, with a fixed tie-breaking rule, and charges the winner the least value at which he would still win, maximizes expected revenue among all BIC auctions;
2. every revenue-maximizing DSIC auction maximizes expected revenue among all BIC auctions;
3. in every revenue-maximizing DSIC auction, every local downward constraint binds at every value profile, so that $p_i(v_{i,k}, \mathbf v_{-i}) = v_{i,k}\,a_i(v_{i,k}, \mathbf v_{-i})$ $- \sum_{l < k}(v_{i,l+1} - v_{i,l})\,a_i(v_{i,l}, \mathbf v_{-i})$, and a bidder wins with positive probability only at profiles where his virtual value is a largest one and is nonnegative.

## Depends on

None.

## Proof depends on

None.

## Sources

- Yiannis Giannakopoulos and Johannes Hahn, "Discrete Single-Parameter Optimal Auction Design", ACM Transactions on Economics and Computation 14(3), Article 11 (2026), doi:10.1145/3789259, Theorem 3.1 (p. 11:7), the virtual values (13) and their ironing (19), which leaves increasing virtual values unchanged (pp. 11:11 and 11:17), Lemma 3.4 with the payment rule (14) (pp. 11:12–11:13), and the complementary-slackness implications for optimal auctions in Section 3.3 and the proof of Point 3 after Lemma 3.9 (pp. 11:17 and 11:19).
