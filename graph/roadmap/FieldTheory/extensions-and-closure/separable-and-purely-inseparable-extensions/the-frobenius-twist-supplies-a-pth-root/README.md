# The Frobenius twist supplies a pth root

Let $k$ be a field of exponential characteristic $p$, meaning $p=1$ in characteristic zero and otherwise $p$ is the prime characteristic. Form $k'$ from a copy of $k$ with the same field operations but with structure map $i:k\to k'$ given by the exponential-characteristic Frobenius. Let $r:k\to k'$ be the ring isomorphism copying an element without changing its underlying value. For every $x\in k$, $r(x)^p=i(x)$.

## Idea

An element $x$ can play two roles in the copied field: as a copied element it still has value $x$, but as a scalar from the base it has value $x^p$. This is why the power on one side matches the structure map on the other.

## Statements

- [Raising the chosen root to the exponential characteristic](raising-the-chosen-root-to-the-exponential-chara.md) — `AdjoinPthRoots.root_pow`.
