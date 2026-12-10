# The PRF step

**The PRF step** (Boneh and Shoup, proof of Theorem 7.9, equation (7.26)). For a forger `A`
with uniform coins on a finite nonempty type that makes at most `Q` tagging queries, the
advantage between the strong forgery experiments against the Carter–Wegman MAC built from `F`
(Game 0) and against the one built from a truly random function `f : R → T`, which serves as
its own key (Game 1), equals the PRF advantage of `prfReduction H Q A.forge` against `F`.
