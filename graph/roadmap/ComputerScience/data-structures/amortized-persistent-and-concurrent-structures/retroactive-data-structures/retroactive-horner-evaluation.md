# Retroactive Horner evaluation

Over a field, maintain two registers $X,Y$, initially zero. The updates add a supplied scalar to $X$ or $Y$, or set $Y\gets XY$; a query returns $Y$. For $a_0,\ldots,a_n$, form the history of $2n+1$ updates that starts by adding $a_n$ to $Y$, and then, for $i=n-1,\ldots,0$, sets $Y\gets XY$ and adds $a_i$ to $Y$.

In the unedited history the final state is $X=0$ and $Y=a_0$. After inserting an update adding $x$ to $X$ before the entire history, the present query returns

$$Y=a_0+a_1x+\cdots+a_nx^n.$$

## Depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)
- [Replaying retroactive update histories](replaying-retroactive-update-histories.md)

## Proof depends on

None.

## Proof sketch

With the insertion, $X=x$ throughout the old history. After the initial assignment by addition, the register $Y$ holds $a_n$. After processing index $i$, it holds $a_i+xY_{i+1}$, where $Y_{i+1}$ was its previous value. Substitution gives Horner's polynomial at index zero. Without the insertion every multiplication resets $Y$ to zero, but the last addition still contributes $a_0$.

## Sources

- [E. D. Demaine, J. Iacono and S. Langerman, “Retroactive data structures”](https://doi.org/10.1145/1240233.1240236), *ACM Transactions on Algorithms* 3(2), Article 13, 2007, §3.1, proof of Theorem 2. The sentence giving $Y=0$ before the insertion omits the last addition; the listed sequence and the polynomial after insertion agree with the calculation above.
