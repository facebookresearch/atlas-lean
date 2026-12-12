# Interior zero count from the endpoint phases

Let $u$ be a nonzero real solution with Prüfer coordinates on $[a,b]$ and use the same continuous angle $\theta$ at both endpoints. Its number of distinct zeros in the *open* interval is

$$
\#\{x\in(a,b):u(x)=0\}
=\left\lceil\frac{\theta(b)}{\pi}\right\rceil
 -\left\lfloor\frac{\theta(a)}{\pi}\right\rfloor-1.
$$

Here $\lceil s\rceil$ is the least integer at least $s$, and $\lfloor s\rfloor$ the greatest integer at most $s$. Neither endpoint is counted, even if its phase is an integer multiple of $\pi$.

## Depends on

- [Prüfer coordinates of a nonzero solution](prufer-radius-and-continuous-phase.md)

## Proof depends on

- [The Prüfer phase crosses half-turns upwards](upward-half-turn-crossings.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=178), AMS Graduate Studies in Mathematics 140, §5.5, pp. 167–168, Lemma 5.14, (5.87)–(5.88) and the accompanying floor and ceiling conventions.
