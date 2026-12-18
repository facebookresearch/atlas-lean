# Correctness of the finite-net test for bounded delta-SMT

Let $n,m\ge1$ and let $k_i\ge1$ for $1\le i\le m$, all integers. Let $D=\prod_{s=1}^n I_s$, where each $I_s$ is a nonempty bounded interval with rational endpoints, and let $K$ be the closure of $D$ in $\mathbb R^n$. For $1\le i\le m$ and $1\le j\le k_i$, let $f_{ij}:K\to\mathbb R$. Fix $\delta\in\mathbb Q$ with $\delta>0$ and $\varepsilon>0$. Assume that $|f_{ij}(x)-f_{ij}(y)|<\delta/4$ for every such $i,j$ whenever $x,y\in K$ and $\|x-y\|_\infty<\varepsilon$, where $\|v\|_\infty=\max_{1\le s\le n}|v_s|$. Let $S\subseteq K\cap\mathbb Q^n$ be finite and satisfy: for each $x\in K$ there is $a\in S$ with $\|x-a\|_\infty<\varepsilon$. For each $a\in S$ and each $i,j$, choose a rational $q_{ij}(a)$ with $|q_{ij}(a)-f_{ij}(a)|<\delta/8$. The test passes if some $a\in S$ satisfies $\bigwedge_{i=1}^m\bigvee_{j=1}^{k_i}(|q_{ij}(a)|<\delta/2)$. Let $\varphi$ assert that some $x\in D$ satisfies $\bigwedge_{i=1}^m\bigvee_{j=1}^{k_i}(f_{ij}(x)=0)$, and let $\varphi^\delta$ be its $\delta$-weakening with $D$ unchanged. Then truth of $\varphi$ implies that the test passes, and passing the test implies truth of $\varphi^\delta$.

## Depends on

- [delta-weakening and delta-complete decision procedures](interval-arithmetic-and-certified-computation/delta-weakening-and-delta-complete-decision-procedures.md)

## Proof depends on

None.

## Sources

- Sicun Gao, Jeremy Avigad, and Edmund M. Clarke, "δ-Complete Decision Procedures for Satisfiability over the Reals", LNAI 7364 (2012), §3, proof of Theorem 3.1, equations (2)–(5) and Cases 1–2, PDF pp. 6–7. http://www.cs.cmu.edu/~sicung/papers/cade2012.pdf
