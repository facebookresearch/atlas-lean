# Firms willing to hire a worker

In a [many-to-many market](../many-to-many-matching/definitions/market.md), let the firm set $F$ be finite and let equality on the worker set $W$ be decidable. For a [pre-matching](pre-matching.md) $\nu$ and a worker $w\in W$, the firms willing to hire $w$ are

$$
V(w,\nu)=\{f\in F : w\in\mathrm{Ch}(\nu(f)\cup\{w\},P(f))\}.
$$

Here $\mathrm{Ch}$ [chooses](../many-to-many-matching/definitions/choice.md) the subset ranked highest by firm $f$'s strict preference $P(f)$ from the workers $\nu(f)$ together with $w$. The firm may drop other workers. If $F$ is empty, so is $V(w,\nu)$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Sections 5.1–5.2 and Definition 5.1.
