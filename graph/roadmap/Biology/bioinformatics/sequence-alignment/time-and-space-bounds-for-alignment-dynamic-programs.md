# Time and space bounds for alignment dynamic programs

This node collects the cost contracts of the dynamic-programming algorithms for pairwise sequence alignment, for
sequences $x$ and $y$ of lengths $m$ and $n$, counting table-cell updates under unit-cost arithmetic.

## Depends on

- [Work and storage for an alignment table](alignment-table-cost-model.md)

## Proof depends on

- [Work and storage for the Needleman–Wunsch score](work-and-storage-for-the-needleman-wunsch-score.md)
- [Work and storage of the Needleman–Wunsch sweep](work-and-storage-of-the-needleman-wunsch-sweep.md)

## Expansion

The global score with linear gaps is treated separately. For the remaining bounds, distinguish initialization from interior updates and specify how to handle empty inputs. Give separate statements for the following tasks.

1. For the local Smith–Waterman score with linear gaps and the global Gotoh score with affine gaps, account for the $\Theta(mn)$ constant-cost updates and $O(\min(m,n))$ score storage on positive lengths. Count the three states of the affine recurrence and specify how the local maximum is retained.
2. For Hirschberg reconstruction, separate the $O(\min(m,n))$ workspace target from the $O(m+n)$ bound including output. Specify the treatment of the recursion stack, boundary cells and base cases when comparing the number of updates with twice $mn$.
3. Give the time and space bounds for reconstruction with affine gaps separately from the score-only case.

## Related topics

- [The Smith–Waterman table](smith-waterman-local-alignment/sw-tab.md)
- [The table computes the optimal local alignment score](smith-waterman-local-alignment/sw-tab-eq-local-score.md)
- [The Gotoh table](gotoh-affine-gap-alignment/gotoh-tab.md)
- [Hirschberg's alignment algorithm](hirschberg-s-linear-space-alignment/hirschberg.md)

## Sources

- MIT OpenCourseWare, [*Introduction to Computational Molecular Biology*, 18.417, Readings](https://ocw.mit.edu/courses/18-417-introduction-to-computational-molecular-biology-fall-2004/pages/readings/), Fall 2004, Lecture 7, More Efficient Alignment, for the chapter assignment.
- Neil C. Jones and Pavel A. Pevzner, *An Introduction to Bioinformatics Algorithms*, MIT Press, 2004, Chapter 7 (not read; unverified).
