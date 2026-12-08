# First Coal Mean eq epoch Sum

For a history `h` with `k > 0` epochs and `m ≥ 2` lineages,
`firstCoalMean h.sizeFn m = epochSum k (m.choose 2) (epochFactor h) h.size`. Each epoch
contributes its survival-to-entry probability times its conditional expected duration.
