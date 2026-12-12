# Vertex pairs at distance at most one in the SAT curves

In Bringmann's two-curve construction, let $Q_k$ consist of the four possible clause points $c_{k,x}^b$ (parity $b\in\{0,1\}$, truth value $x\in\{T,F\}$), the assignment start $r_k$ and the controls $s_k,t_k$. Include also $s_2^*,t_2^*$ in $Q_2$. No pair in $Q_1\times Q_2$ has Euclidean distance in $(1,1.001]$. The pairs at distance at most $1$ are exactly:

- $(q,s_2)$ and $(q,t_2)$ for all $q\in Q_1$;
- $(s_1,q)$ for all $q\in Q_2\setminus\{t_2^*\}$, and $(t_1,q)$ for all $q\in Q_2\setminus\{s_2^*\}$;
- $(r_1,r_2)$;
- $(c_{1,x}^b,c_{2,y}^b)$ for equal parity $b$ and at least one of $x,y$ true.

## Depends on

- [The two curves encoding a CNF formula](split-assignment-curves.md)

## Proof depends on

None.

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §3.1, Lemma 3.3 and the definitions of $Q_1,Q_2$ immediately before it.
