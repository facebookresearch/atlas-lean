# Workers willing to add a firm

In a [many-to-many market](../many-to-many-matching/definitions/market.md), let the worker set $W$ be finite and let equality on the firm set $F$ be decidable. For a [pre-matching](pre-matching.md) $\nu$ and a firm $f\in F$, the workers willing to add $f$ are

$$
U(f,\nu)=\{w\in W : f\in\mathrm{Ch}(\nu(w)\cup\{f\},P(w))\}.
$$

Here $\mathrm{Ch}$ [chooses](../many-to-many-matching/definitions/choice.md) the subset ranked highest by worker $w$'s strict preference $P(w)$ from the firms $\nu(w)$ together with $f$. The worker may drop other firms. If $W$ is empty, so is $U(f,\nu)$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Sections 5.1–5.2 and Definition 5.1.
