# Core-selecting package auctions and truncation reports

A seller (player $0$) and bidders $j = 1, \dots, J$ form the player set $N$. Bidder $j$ has a finite set of packages $X_j \ni \varnothing$ and quasilinear value $u_j(x_j) \ge 0$ with $u_j(\varnothing) = 0$; the seller has a feasible set $X_0 \subseteq X_1 \times \dots \times X_J$ containing the no-sale assignment and a value $u_0$ on it. An assignment is feasible for coalition $S$ if it lies in $X_0$ and gives non-null packages only when the seller and that bidder are in $S$, and

$$
w_u(S) = \max_{x \in F(S)} \sum_{j \in S} u_j(x_j).
$$

The *core* is the set of payoff vectors $\pi \ge 0$ with $\sum_{j \in N} \pi_j = w(N)$ and $\sum_{j \in S} \pi_j \ge w(S)$ for all $S \subseteq N$. A direct auction mechanism $(f, P)$ maps reported values $\hat u$ to an assignment and payments; it is *core-selecting* if the resulting payoffs lie in the core for the reported values, which forces the assignment to maximize total reported value. Bidder $j$'s *Vickrey payoff* is $\bar\pi_j = w_u(N) - w_u(N - j)$. A report is the *$\alpha$ truncation* of $u_j$ if $\hat u_j(x_j) = u_j(x_j) - \alpha$ for all non-null $x_j$; these are exactly the reports that rank all non-null package-payment pairs truthfully. A core imputation is *bidder optimal* if no other core imputation gives every bidder at least as much and some bidder more.

## Depends on

None.

## Proof depends on

None.

## Sources

- Robert Day and Paul Milgrom, "Core-selecting package auctions", International Journal of Game Theory 36(3–4) (2008), 393–407, doi:10.1007/s00182-007-0100-7, Sections 2 and 4, equations (1)–(2), Lemmas 1–2 and the definition of bidder optimality (pp. 398–400, 402).
