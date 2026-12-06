# Adjusted PValues

Adjusted p-values, capped at one, obtained by inverting Holm's rejection procedure
when `useHolm = true`, or Benjamini–Hochberg's procedure otherwise. For p-values in `[0,1]`,
this is the usual adjusted p-value: the infimum of rejection levels, capped at one.
Including one makes the defining set nonempty even when Holm never rejects a gene at a
level in `[0,1]`. Strict comparison with a significance level preserves the boundary rule.
