# States of the rank-based Büchi complement

For a type `State` and a rank bound `N`, a
state consists of a finite set `support` of elements of `State`, a finite set `owing` of elements
of `State`, and a level ranking `rank` that assigns to every element of `State` a value in
`Fin (N + 1)`, that is a number in `{0, …, N}`.

## Sources

- O. Kupferman and M. Y. Vardi, "Weak alternating automata are not that weak", *ACM Transactions on Computational Logic* 2 (2001), 408-429, Section 5.2, where a state is a level ranking with values in `{0, …, 2n}` or undefined, together with a set of states; here the states with a defined rank form the separate set `support`, as in S. Schewe, "Büchi complementation made tight", *STACS 2009*, LIPIcs 3 (2009), 661-672, Proposition 2.2.
