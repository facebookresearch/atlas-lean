---
declaration: def
---

# Boundary groups for the tensor increment

For $n\ge2$, a boundary group is $(g,e,f,A,S,\alpha,\beta)$, with $g\in K_{n+1}$, $e,f\in[q_n]$, $A\in\mathcal V_g^{(n)}$, $S\in\mathcal S_n$, and $\alpha,\beta\in D_{n-1}$. In the column refinement use pairs $(a,b)\in D_n\times D_{n+1}$ with prefixes $\alpha,\beta$, $a_n^0=e,b_n^1=f,a_n^1\in S,b_n^0\in A,b_{n+1}=g$. In the row refinement transpose these constraints: $b_{<n}=\alpha,a_{<n}=\beta,b_n^0=e,a_n^1=f,b_n^1\in S,a_n^0\in A,a_{n+1}=g$. The group tensors are the corresponding sums from the two refinements.

## Construction

The fixed child makes the appropriate coarse and full row-column labels injective. The group conditions select the matching block for the functional and the cross blocks for the deleted-child vector.

## Depends on

- [The two-sided telescoping refinement](../tensor-certificate-construction/two-sided-tensor-refinement.md)
- [Hadamard data at every stage](../hadamard-and-partition-data/stage-hadamard-data.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), H,H-prime and group data(3.4), original scan printed p98.
