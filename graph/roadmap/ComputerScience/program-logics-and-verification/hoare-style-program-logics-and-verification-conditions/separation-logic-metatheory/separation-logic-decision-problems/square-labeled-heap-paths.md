# Local heap constraints force a square-labeled path

Let $L$ be a set of locations, $D\subseteq L$ a finite set of allocated locations, $p:D\to L$ the successor map, and $\lambda:D\to\mathbb Z$ an integer labeling. Fix a head $s\in D$ and an endpoint $b\in L\setminus D$. Suppose that:

1. The map $p$ is injective, no member of $D$ points to $s$, and every successor lies in $D\cup\{b\}$.
2. For every $u\in D$ with $p(u)\in D$, the labels satisfy $\lambda(u)<\lambda(p(u))$.
3. The successor $p(s)$ lies in $D$, and $\lambda(s)=0$ and $\lambda(p(s))=1$.
4. For every $u\in D$ for which $v=p(u)$ and $w=p(v)$ both lie in $D$, the gaps satisfy $\lambda(w)-\lambda(v)=\lambda(v)-\lambda(u)+2$.

**Lemma.** There is an integer $N\ge1$ and a listing $u_0,\ldots,u_N$ of the distinct elements of $D$ such that $u_0=s$, $p(u_i)=u_{i+1}$ for $0\le i<N$, $p(u_N)=b$, and $\lambda(u_i)=i^2$ for $0\le i\le N$. The location $b$ has no label in this statement.

## Proof

Following successors from any allocated location must reach $b$: otherwise the path stays in the finite set $D$, so it repeats a vertex, contradicting strict label increase. This also rules out a self-loop. Compare any such path to the path from $s$ by tracing the two paths backward from $b$. The paths agree for as many steps as both are defined because every vertex has at most one predecessor. A path longer than the one from $s$ would give $s$ a predecessor, which is forbidden. Therefore every allocated vertex lies on the path from $s$. That path contains at least two allocated vertices because $p(s)\in D$.

The first gap is $1$, and each subsequent gap between allocated vertices is $2$ larger than its predecessor. Inductively, the gap from $u_i$ to $u_{i+1}$ is $2i+1$ for $0\le i<N$. Starting at label $0$ and using $i^2+2i+1=(i+1)^2$ gives the claimed labels.

## Sources

- Andrew Reynolds, Radu Iosif and Cristina Serban, *Reasoning in the Bernays-Schönfinkel-Ramsey Fragment of Separation Logic*, VMCAI 2017, [published version](https://doi.org/10.1007/978-3-319-52234-0_25). This is the finite-path argument behind the list, acyclicity, and square-gap clauses in [arXiv:1610.04707v2](https://arxiv.org/pdf/1610.04707v2), §3.4, pp. 14–15, Theorems 4 and 5.
