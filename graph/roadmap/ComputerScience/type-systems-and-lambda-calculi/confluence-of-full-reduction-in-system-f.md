# Confluence of full reduction in System F

Consider [well-typed scoped terms of Church-style System F](system-f/the-five-typing-rules-of-pure-system-f/typing.md) in fixed type-variable and term contexts. Write $M \to_F^* N$ when $M$ reduces to $N$ by zero or more [full reduction steps](system-f/scoped-pure-system-f/full-step.md). These steps allow both term and type beta contraction, including under binders.

Full reduction is confluent: if $M \to_F^* N_1$ and $M \to_F^* N_2$, there is a System F term $P$ with $N_1 \to_F^* P$ and $N_2 \to_F^* P$.

## Depends on

- [Extrinsic typing of pure System F terms](system-f/the-five-typing-rules-of-pure-system-f/typing.md)
- [One-step full reduction of System F terms](system-f/scoped-pure-system-f/full-step.md)

## Sources

- M. H. B. Sørensen and P. Urzyczyn, [*Lectures on the Curry–Howard Isomorphism*](http://disi.unitn.it/~bernardi/RSISE11/Papers/curry-howard.pdf), lecture notes, University of Copenhagen, May 1998, §12.3, Definition 12.3.8, p. 199 (object and type beta reduction; “in particular it is Church-Rosser and preserves types”).

- J.-Y. Girard, Y. Lafont and P. Taylor, [*Proofs and Types*](https://www.paultaylor.eu/stable/prot.pdf), Cambridge University Press, 1989, §11.1, pp. 81–82 (term formation and type beta), and §11.5.1, p. 89 (Church–Rosser for System F). Section 4.1, pp. 22–23, states the common-reduct form and the normal-form uniqueness consequence.
