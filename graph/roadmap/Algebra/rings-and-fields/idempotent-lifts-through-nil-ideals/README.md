# Lifting idempotents through nil ideals

Let $f:R\to S$ be a unital homomorphism of associative rings. Assume that every element of $\ker f$ is nilpotent. Let $J$ be a finite index set and let $(b_j)_{j\in J}$ consist of idempotents in $f(R)\subseteq S$. Suppose $b_j b_k=0$ for $j\ne k$ and $\sum_{j\in J} b_j=1_S$. Then one can choose lifts $e_j\in R$ with all four properties

$$ e_j^2=e_j,\qquad f(e_j)=b_j,\qquad e_je_k=0\ (j\ne k),\qquad \sum_{j\in J}e_j=1_R. $$

In particular the sum requirement is imposed in $R$, not just after applying $f$.

## Idea

Lifting each idempotent separately does not yet preserve orthogonality or the sum. Keeping one lift orthogonal to previously chosen ones is what makes the family construction possible.

## Statements

- [Lifting a finite orthogonal family whose sum is one](lifting-a-complete-family.md)
- [A polynomial correction for a nilpotent idempotency defect](correcting-a-nilpotent-defect.md) — gives a correction before one tries to lift a family.
- [An idempotent in the image of a ring map with nil kernel lifts](lifting-one-idempotent.md) — constructs a single lift without imposing relations between different lifts.
- [Lifting while keeping a prescribed idempotent orthogonal](keeping-an-orthogonal-idempotent.md) — maintains orthogonality when adding one lift to a family.
- [Simultaneous lifts of a finite orthogonal family](lifting-an-orthogonal-family.md) — lifts the family without yet prescribing its sum.
- [Commuting idempotents with nilpotent difference are equal](commuting-idempotents-with-nilpotent-difference.md) — explains when two commuting candidates must coincide.
- [Uniqueness of the idempotent lift from a commutative ring](unique-lift-from-a-commutative-ring.md) — specializes uniqueness to a commutative source.

## Sources

- J. Lambek, [*On the Ring of Quotients of a Noetherian Ring*](https://doi.org/10.4153/CMB-1965-019-6), *Canadian Mathematical Bulletin* 8 (1965), Part I, Lemma 1 and Proposition 1, p. 280, for a fixed orthogonal idempotent and for simultaneous orthogonal lifts.
- J. Thévenaz, [*Lifting idempotents and Clifford theory*](https://infoscience.epfl.ch/server/api/core/bitstreams/bb2cf789-de90-45f8-83ac-9040919e8edd/content), *Commentarii Mathematici Helvetici* 58 (1983), §1, Theorem 1 and its proof, pp. 86–87, for a finite complete system under the hypotheses stated there.
- Altman and Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (3.28), p. 14, solution p. 170, for commutative nil quotients.
