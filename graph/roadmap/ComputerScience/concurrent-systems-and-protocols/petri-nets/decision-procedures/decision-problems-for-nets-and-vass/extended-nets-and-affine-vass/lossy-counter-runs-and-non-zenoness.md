# Infinite lossy counter runs and non-zeno computations

Let $L$ be a lossy counter machine with reset instructions, initial state $q_0$ and counters $c_1,\ldots,c_4$. Form a dense-timed Petri net with one place for each state and each counter, an extra place $s$ and two private places $a_i,b_i$ for each instruction $i$. All these places are distinct. In the list of firings below, $p[k]$ denotes a token at place $p$ with age exactly $k$ (arc interval $[k,k]$), and $p[*]$ allows any age in $[0,\infty)$. The left side lists the inputs and the right side the outputs.

- Include $s[0] \to s[0]+c_1[0]$ and $s[0] \to q_0[*]$.
- For each counter $u$, include $u[0] \to \varnothing$, with no outputs.
- For each instruction $i$ from state $q$ to state $q'$ acting on counter $c$, include the following firings:
    - $q[*] \to a_i[0]$, with the additional input $c[0]$ for a decrement only;
    - $a_i[1] \to b_i[0]$;
    - $b_i[0]+u[1] \to b_i[0]+u[0]$ for each counter $u$, except that a reset omits this firing for $u=c$;
    - $b_i[0] \to q'[*]$, with the additional output $c[0]$ for an increment only.

These are all the discrete transitions. From a single token of age zero at $s$, the net admits an infinite computation of infinite total delay if and only if $L$ admits an infinite run starting in state $q_0$ with counter values $(n,0,0,0)$ for some integer $n \ge 0$.

## Depends on

- [Dense-timed Petri nets and their computations](dense-timed-petri-nets.md)
- [Lossy counter machines with reset instructions](lossy-counter-machines-with-reset-instructions.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, Pritha Mahata and Richard Mayr, "Dense-Timed Petri Nets: Checking Zenoness, Token Liveness and Boundedness", *Logical Methods in Computer Science* 3(1:1), 2007, <https://doi.org/10.2168/LMCS-3(1:1)2007>; read in [arXiv:cs/0611048v2](https://arxiv.org/abs/cs/0611048v2), Section 6.2, Figures 14–18 and Lemma 6.2, pp. 49–54.
