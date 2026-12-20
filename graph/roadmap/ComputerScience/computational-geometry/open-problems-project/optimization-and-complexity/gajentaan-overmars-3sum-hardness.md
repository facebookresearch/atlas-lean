# 3SUM-hardness in computational geometry

On the real RAM, Gajentaan and Overmars call a problem $P$ **3SUM-hard** if there is a function $f(n)=o(n^2)$ with the following property. Given any set $S$ of $n$ integers, one can decide whether there exist $a,b,c\in S$ with $a+b+c=0$ by solving a constant number of instances of $P$, each of size $O(n)$, and doing $O(f(n))$ additional work. The three values are not required to be distinct. It is 3SUM that is solved using $P$, not the other way around.

## Depends on

- [Reductions with a constant number of linear-size instances](linear-size-oracle-reductions.md).

## Proof depends on

None.

## Sources

- A. Gajentaan and M. H. Overmars, [On a class of $O(n^2)$ problems in computational geometry](https://doi.org/10.1016/0925-7721%2895%2900022-2), *Computational Geometry* 5 (1995), pp. 166–168, Definitions 2.1 and 3.1 and the problem 3SUM.
