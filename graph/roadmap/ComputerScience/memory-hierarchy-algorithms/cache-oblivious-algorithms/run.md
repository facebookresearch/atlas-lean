# Run

Start with an empty, fully associative cache and serve the translated line requests by
evicting the resident line whose next access is furthest in the future, when eviction is needed.
The events record requested and evicted line indices, not word addresses.
