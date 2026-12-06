# Binary search for an integer root

`bisectRoot n b` returns the floor of the `b`-th root
of the natural number `n` for `b > 0`; at `b = 0` it returns `1` without a search. Its first cost
counts trial powers and its second counts arithmetic and comparison operations, including setup
and the zero-exponent test. Powers are evaluated with cap `n + 1`.
