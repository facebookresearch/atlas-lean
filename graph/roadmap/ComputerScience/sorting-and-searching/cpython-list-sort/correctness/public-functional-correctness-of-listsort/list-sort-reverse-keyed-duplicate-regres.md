# List Sort reverse keyed duplicate regression

Kernel-checked, inhabited keyed reverse-mode boundary witness with
duplicate keys.  The raw-result equation ties every semantic conjunct to the
actual `listSort?` execution.  Sortedness fixes descending key order, the
stable-occurrence predicate keeps equal keys in increasing origin order, and
the entry snapshot keeps each payload paired with its original occurrence.

This deliberately avoids reducing the complete evaluator inside the kernel:
the public correctness theorem supplies the witness and all three observable
postconditions without another exact-output evaluation.
