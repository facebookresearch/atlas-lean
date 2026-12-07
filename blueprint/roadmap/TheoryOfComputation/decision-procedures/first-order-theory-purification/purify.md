# Purify

Purify a conjunction of literals over disjoint component signatures, giving one pure block
per component. `owner` assigns each function or relation symbol to exactly one component;
`fallback` provides a block for literals with no nonlogical symbols. Original variables are
injected by `Sum.inl` and a fresh name is `Sum.inr` of the address of an input occurrence.
