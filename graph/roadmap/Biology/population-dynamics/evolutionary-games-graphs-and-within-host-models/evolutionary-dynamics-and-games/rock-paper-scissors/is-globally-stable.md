# Global stability

`z` is a globally stable rest point (Hofbauer and Sigmund 2003, §2.2,
p. 482): `z` is a rest point of the replicator equation, it is Lyapunov stable on the simplex
(`EvolutionaryFolkTheoremWanted.IsLyapunovStable`, which includes that `z` lies in the simplex),
and every solution on `[0, ∞)` starting in the simplex (`IsMixed (x 0)`) with `xᵢ(0) > 0` for
every `i` with `zᵢ > 0` converges to `z`. For an interior `z` these are the solutions starting in
the interior of `S₃`.
