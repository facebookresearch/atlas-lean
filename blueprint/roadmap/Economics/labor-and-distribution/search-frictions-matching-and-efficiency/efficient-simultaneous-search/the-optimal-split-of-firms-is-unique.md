
# The optimal split of firms is unique

In the [two-location planning problem](two-location-planning-problem-with-two-applications.md) with $v > 0$, $g_1 \ge 0$ and $g_2 > 0$, the output $\tilde M$ is strictly concave on $(0, 1)$, and it has a unique maximizer $r^* \in (0, 1)$, the unique solution of the condition of [the safe-location page](the-safe-location-has-the-shorter-queue.md).

## Depends on

- [Two-location planning problem with two applications](two-location-planning-problem-with-two-applications.md)
- [The safe location has the shorter queue](the-safe-location-has-the-shorter-queue.md)

## Proof depends on

- [Marginal output of moving firms between locations](marginal-output-of-moving-firms-between-locations.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- strict concavity of $\tilde M$ on $(0, 1)$ is proved from the derivative on [the marginal-output page](marginal-output-of-moving-firms-between-locations.md). The source states the second derivative of $\tilde M$ in its note 15, and refers to an earlier version of the paper (Kircher 2006, Lemma 1, part 1) for the "tedious algebra" behind uniqueness (proof obligation);
- the limits of $d\tilde M/dr$ as $r \to 0$ and $r \to 1$ are shown to have opposite signs, so that the maximizer is interior (proof obligation).

## Sources
- P. Kircher, "Efficiency of simultaneous search", *Journal of Political Economy* 117(5):861–913, 2009, <https://doi.org/10.1086/644791> (version read: the typeset journal article): Section III, with the standing hypotheses $v > 0$ and $g_2 > 0$ of Lemma 1 (p. 873) and $g$ in the unit simplex, and the discussion after (8) on p. 875 with notes 14 and 15: (8) determines the optimal fraction of firms uniquely, the uniqueness proof being given in Kircher (2006, Lemma 1, part 1), and optimality is ensured by global concavity, note 15 stating that $d^2\tilde M/dr^2 < 0$.
