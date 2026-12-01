# Clock bound

For a fixed verifier and a finite range with a fixed bitstring encoding, there exists a polynomial $q$ with the following property. For every deterministic strategy, input $x$ of length $n$, private tape of exactly the scheduled length and prefix of $i\leq k(n)$ messages, let $v_i$ be the supplied verifier view after that prefix. With $k$ the message schedule and $p_s,p_d$ the send and decision machine clocks,

$$
(k(n)+1)\bigl(p_s(|v_i|)+p_d(|v_i|)\bigr)\leq q(n).
$$

## Interpretation

The clocks are evaluated on a view already supplied to a routine. The inequality is not a step count for constructing or copying that view.
