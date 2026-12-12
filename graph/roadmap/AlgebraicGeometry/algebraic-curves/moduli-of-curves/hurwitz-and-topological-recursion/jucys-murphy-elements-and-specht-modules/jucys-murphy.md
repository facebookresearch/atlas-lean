# Jucys–Murphy elements

`jucysMurphy d k` is $\sum_{i < k} (i\ k)$, the sum of `MonoidAlgebra.single (Equiv.swap i k) 1`
over the indices $i < k$, with zero-based indices. In one-based labels this is
$J_{k+1} = \sum_{1 \le i < k+1} (i,\ k+1)$; index zero gives $J_1 = 0$.
