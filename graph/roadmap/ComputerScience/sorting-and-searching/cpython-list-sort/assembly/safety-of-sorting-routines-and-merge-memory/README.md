# Safety of the sorting routines and of temporary merge memory

Memory safety of CPython's list sort at assembly level: the binary insertion sort, run counting, galloping, the merge routines, slice movement and the temporary merge memory.

- [Aggregate temporary merge-memory safety](aggregate-temporary-merge-memory-safety/README.md)
- [Binarysort Safety](binarysort-safety/README.md)
- [Count Run Safety](count-run-safety/README.md)
- [Found New Run Safety](found-new-run-safety/README.md)
- [Gallop Left Safety](gallop-left-safety/README.md)
- [Gallop Right Safety](gallop-right-safety/README.md)
- [Merge At Safety](merge-at-safety/README.md)
- [Merge Force Collapse Safety](merge-force-collapse-safety/README.md)
- [Merge Getmem Request Bound](merge-getmem-request-bound/README.md)
- [Merge Getmem Storage Valid](merge-getmem-storage-valid/README.md)
- [Merge Hi Safety](merge-hi-safety/README.md)
- [Merge Lo Safety](merge-lo-safety/README.md)
- [Safety of the sortslice movement primitives](safety-of-the-sortslice-movement-primitives/README.md)
- [Semantic validation for the real merge-memory trace](semantic-validation-for-the-real-merge-memory-tr/README.md)
- [Shared traced gallop safety support](shared-traced-gallop-safety-support/README.md)
- [Slice-reversal safety](slice-reversal-safety/README.md)
- [Temp Storage Liveness](temp-storage-liveness/README.md)
