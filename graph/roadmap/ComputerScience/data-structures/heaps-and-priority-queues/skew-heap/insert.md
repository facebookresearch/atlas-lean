# Insert

Insert a label by skew-merging its singleton tree first:
`insert a t = merge (.node .leaf a .leaf) t`. No heap hypothesis is
part of the definition. (T. Nipkow (ed.), *Functional Data Structures
and Algorithms*, 2025, §14.1.)
