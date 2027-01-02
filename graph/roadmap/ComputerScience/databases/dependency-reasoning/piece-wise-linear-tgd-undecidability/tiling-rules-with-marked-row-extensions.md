# Tiling rules with marked row extensions

Over the tiling database add ternary predicates $A$ and $P$ and binary predicates $B$, $K$ and $\mathrm{CTiling}$. Write $A(c,s,e)$ for a row identifier with its first and last tiles, $B(c,s)$ for a singleton and $P(c,d,t)$ for an extension of row $c$ to row $d$ by tile $t$. The first argument of $K$ is the upper row. These are intended readings, not uniqueness constraints on models.

Let $\Sigma_*$ consist of the following six TGDs. Each line is one rule, with commas for conjunction and all variables universal except the displayed existential witnesses.

$$
\begin{aligned}
\mathrm{Tile}(s)&\to\exists c\,(A(c,s,s),B(c,s)),\\
A(c,s,e),H(e,t)&\to\exists d\,(A(d,s,t),P(c,d,t)),\\
B(c,s),B(d,t),V(s,t)&\to K(c,d),\\
K(c,d),P(c,i,s),P(d,j,t),V(s,t)&\to K(i,j),\\
A(c,s,e),\mathrm{Start}(s),\mathrm{Left}(s),\mathrm{Right}(e)&\to\mathrm{CTiling}(c,s),\\
\mathrm{CTiling}(c,u),K(c,d),A(d,s,e),\mathrm{Left}(s),\mathrm{Right}(e)&\to\mathrm{CTiling}(d,s).
\end{aligned}
$$

## Depends on

- [Database of a tiling system](tiling-system-database.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Proof depends on

None.

## Expansion

Contrast the [original rules](row-and-candidate-tiling-tgds.md) with the two changes: check the left border in the initial rule and advance compatibility only through two marked extensions. Each extension uses one shared existential witness for its two head atoms.

## Sources

For the original row construction see G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*, TODS accepted manuscript, §5, pp. 22–23. The marked rules are defined here.
