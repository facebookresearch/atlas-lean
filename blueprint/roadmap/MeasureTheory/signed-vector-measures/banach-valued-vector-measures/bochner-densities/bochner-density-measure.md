# The vector measure defined by a Bochner density

Let \(\mu\) be a measure and \(E\) a real normed space, not necessarily complete. For any \(f:\Omega\to E\), its density vector measure \(m_f\) sends each measurable \(A\) to \(\int_A f\,d\mu\) if \(f\) is integrable. It is zero on nonmeasurable sets, and is the zero vector measure if \(f\) is not integrable. The Bochner integral itself is defined to be zero when \(E\) is incomplete.

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). §2.1 formula m=f.mu; native withDensity constructor
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.Measure.withDensityᵥ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/WithDensity.lean#L43).
