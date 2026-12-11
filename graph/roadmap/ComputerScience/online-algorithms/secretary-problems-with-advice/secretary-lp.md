# Linear-programming characterization of the classical secretary problem

Let $n\ge1$ distinct candidates arrive in uniformly random order, with no advice. Write $b_i(x)=(1-\sum_{j=1}^{i-1}x_j)/i$ for $1\le i\le n$, and let $V_n$ be the maximum of $\sum_{i=1}^n(i/n)x_i$ subject to $0\le x_i\le b_i(x)$. For any independent random seed with a fixed probability law, the optimal probability of hiring the best candidate using only the observed relative ranks and the seed equals $V_n$. Some maximising vector has a cutoff $1\le t\le n+1$ with $x_i=0$ for $i<t$ and $x_i=b_i(x)$ for $i\ge t$. There also exists a cutoff $1\le u\le n+1$ for which hiring the first record at or after $u$, or nobody if there is none, is admissible and attains $V_n$. As $n\to\infty$, $V_n\to 1/e$.

## Expansion

Statement prerequisites:

- [Secretary problems with advice](secretary-with-advice-model.md)

Proof prerequisites:

- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, [*Secretaries with Advice*, arXiv:2011.06726v1](https://arxiv.org/pdf/2011.06726v1). In the case without advice (§2.1, Example 1), their variable in Figure 1 is $z(i,0)=i x_i$. Section 3, equations (4)–(5) and Propositions 9–10 (p. 10), give the prefix constraints, objective and correspondence with stopping rules. Section 4 (p. 12 and the proof of Proposition 13 on p. 14) describes the optimal cutoff and why the variables vanish before it and reach their upper bounds from it onwards. The discussion on p. 5 gives the limiting success probability $1/e$. The deterministic cutoff needs no random seed; the convention $n+1$ means never hiring.
- Niv Buchbinder, Kamal Jain and Mohit Singh, [*Secretary Problems via Linear Programming*, author’s IPCO 2010 version](https://www.cs.mcgill.ca/~mohit/publications/sec-ipco-final.pdf), §2, Figure 1 and Lemmas 1–2 (PDF pp. 6–7), give the classical linear program in the variables $p_i=x_i$. Lemma 3 gives the asymptotic upper bound. Journal version: *Mathematics of Operations Research* 39(1) (2014).
