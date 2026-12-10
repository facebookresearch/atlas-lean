# Representation of reference paths by linked auxiliary trees

The state `s` represents
the reference tree `P` when all of the following hold:
1. the linked tree is ordered;
2. every key occurs at exactly one address of the linked tree;
3. the auxiliary paths are pairwise distinct;
4. every occupied node of `P` lies on exactly one auxiliary path;
5. every auxiliary path is a nonempty duplicate-free chain of occupied nodes of `P`;
6. every auxiliary tree is a valid red-black tree holding exactly its path's keys, with correct
caches;
7. every auxiliary tree equals the restriction of the linked tree below its root, and the
component whose path starts at the root of `P` is rooted at the root of the linked tree;
8. every child component is rooted below its parent's root at the empty slot where comparison
searches for its keys leave the parent's tree. Clauses 7 and 8 are stated via the `Prop`
relations `IsSubtreeAt`, `IsRestrict` and `IsSearchAddress`.
