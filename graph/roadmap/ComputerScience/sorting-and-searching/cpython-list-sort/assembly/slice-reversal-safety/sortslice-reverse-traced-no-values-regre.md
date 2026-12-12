# Sortslice Reverse Traced no values regression

A concrete no-values execution reverses the paired snapshot while emitting
only key-array events, pinning the source's `if (values != NULL)` guard.
