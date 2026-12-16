# Descent Number eq perm Descents

For every n : ℕ and σ : Equiv.Perm (Fin n), the adjacent-descent count agrees with the
existing permutation statistic: descentNumber σ = MetaMathlibExt.permDescents σ. Both count
j with j.val+1<n and σ(j+1)<σ(j), omitting the final position and allowing n=0.
